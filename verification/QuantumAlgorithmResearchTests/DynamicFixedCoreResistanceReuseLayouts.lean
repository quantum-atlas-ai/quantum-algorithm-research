module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.HeavyChainLayout
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotGraph
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PreparedTreeSolve
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.HeavyChainLayout
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotGraph
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntervalCycleCache
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PreparedTreeSolve

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

private def unitPacked : PackedConductance 4 8 :=
  ⟨16, -4, by decide⟩

private def cliqueWithLeaves (r : Nat) : Array (PivotEdge (r * r) 4 8) := Id.run do
  let mut edges := #[]
  for i in [:r * r] do
    if hi : i < r * r then
      if i < r then
        for j in [:i] do
          if hj : j < r * r then
            edges := edges.push ⟨⟨i, hi⟩, ⟨j, hj⟩, unitPacked⟩
      else
        edges := edges.push ⟨⟨i, hi⟩, ⟨0, Nat.zero_lt_of_lt hi⟩, unitPacked⟩
  return edges

private def cliqueProbe (r : Nat) : Bool := Id.run do
  let graph := IndexedPivotGraph.build (cliqueWithLeaves r)
  let mut eligible := #[]
  for i in [r:r * r] do
    if hi : i < r * r then eligible := eligible.push (⟨i, hi⟩ : Fin (r * r))
  let cost := r * r - r
  let (res, remaining) := graph.run eligible cost (fun _ =>
    ({ pivot := [0], draws := fun _ => ([0], [0]) } : IndexedPivotGraph.StepWords 16))
  match res with
  | none => return false
  | some (out, live) => return (live.isEmpty && remaining == 0 && out.edges.size == r * (r - 1) / 2)

-- Every visited row has exactly one edge, regardless of the retained clique.
#guard [4, 8, 12, 16].all cliqueProbe

private def ladder (r : Nat) : Array (LayoutResistor (2 * r)) := Id.run do
  let mut edges := #[]
  for i in [:r] do
    if hi : i < 2 * r then
      if hj : r + i < 2 * r then
        edges := edges.push ⟨⟨i, hi⟩, ⟨r + i, hj⟩, 1⟩
  for rail in [:2] do
    for i in [:r - 1] do
      let j := rail * r + i
      if hj : j < 2 * r then
        if hk : j + 1 < 2 * r then
          edges := edges.push ⟨⟨j, hj⟩, ⟨j + 1, hk⟩, 1⟩
  return edges

-- A weighted tree with more than one level must not store its height
-- as a deferred flow increment.
#guard ((HeavyChainLayout.initializeWeights #[2, 3, 5, 7] 2 0).cellAt
  (fun i => i == 1)) == (3, 0)

private def ladderProbe (r : Nat) : Bool := Id.run do
  if h : 0 < 2 * r then
    let edges := ladder r
    let ids := (List.range (2 * r - 1)).foldl (fun ids i => ids.push i) #[]
    let some layout := HeavyChainLayout.prepare edges ⟨0, h⟩ ids | return false
    if (layout.start.cellAt (fun _ => false)).2 != 0 then return false
    let mut total := (ids.size : Int)
    for intervals in layout.cycles do
      let row := (cacheIntervalCycle layout.start intervals).1
      if row.denominator != 4 then return false
      total := total + (row.denominator - 1)
    return layout.cycles.size == r - 1 && total == Int.ofNat (5 * r - 4)
  else
    return false

-- A rail plus all rungs yields stretch three on each missing rail edge.
-- The cache records the same three tree edges plus the chord.
#guard [4, 8, 16, 32].all ladderProbe

-- The generated root path of vertex 2 receives the signed demand.
#guard
  let edges : Array (LayoutResistor 3) := #[⟨0, 1, 2⟩, ⟨1, 2, 3⟩]
  match HeavyChainLayout.prepare edges 0 #[0, 1] with
  | none => false
  | some layout =>
    let demand (v : Fin 3) := if v = 2 then (-2 : ℤ) else 0
    let loaded := (layout.route demand).1
    (loaded.readCycleBlocks (layout.rootBlocks 2)).1 == -10 &&
      (loaded.readCycleBlocks (layout.rootBlocks 1)).1 == -4

private def parallelResample : Option (Array (ConductanceEdge (Fin 2) 8)) :=
  IndexedPivotGraph.resample (b := 8) #[⟨0, 1, 6⟩, ⟨0, 1, 6⟩] #v[1, 3] 4
    (fun i => [BitVec.ofNat 8 i.val])

-- The two parallel occurrences have probabilities 1/4 and 3/4.
-- With four draws, their respective stored weights are 6 and 2.
#guard (parallelResample.map fun out => out.map fun e => e.word.toNat) == some #[6, 2, 2, 2]

-- Successful zero-weight draws are dropped. A rejected tape fails the
-- same sparse output path without emitting a prefix of the graph.
#guard
  let edges : Array (ConductanceEdge (Fin 2) 8) := #[⟨0, 1, 1⟩]
  (IndexedPivotGraph.resample (b := 8) edges #v[1] 2 (fun _ => [0])).map Array.size == some 0 &&
    (IndexedPivotGraph.resample (b := 8) edges #v[1] 2 (fun i => if i = 0 then [0] else [])).isNone

#print axioms HeavyChainLayout.initializeWeights_spec
#print axioms HeavyChainLayout.SolverLayout.route_feasible
#print axioms HeavyChainLayout.SolverLayout.cycleSampler_stretch

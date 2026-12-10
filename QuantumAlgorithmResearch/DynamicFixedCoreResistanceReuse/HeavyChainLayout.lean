module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntervalCycleCache

/-!

# Heavy-chain layout for a supplied weighted tree
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- The explicit positive resistor table used by the low-stretch routine. -/
structure LayoutResistor (n : ℕ) where
  source : Fin n
  target : Fin n
  resistance : ℕ

/-- A tree edge is oriented from its child towards its parent in the
layout. Retain its original graph ID so parallel edges stay distinct. -/
structure TreeLayoutArc (n : ℕ) where
  parent : Fin n
  edgeId : ℕ
  depth : ℕ

/-- Vertex slots in heavy-first traversal order. Each non-root slot
holds its parent edge. The root slot is reserved. -/
structure HeavyChainLayout (n : ℕ) where
  root : Fin n
  parent : Vector (Option (TreeLayoutArc n)) n
  head : Vector (Fin n) n
  slot : Vector ℕ n
  order : Array (Fin n)

namespace HeavyChainLayout

variable {n : ℕ}

/-- Consume tree IDs returned for this resistor table. Reject invalid
IDs, nonpositive selected lengths, excess IDs or disconnection.
The root traversal, subtree sizes and heavy-first layout each use
a bounded number of visits to the selected tree edges. -/
def build (edges : Array (LayoutResistor n)) (root : Fin n) (treeIds : Array ℕ) :
    Option (HeavyChainLayout n) := do
  if treeIds.size + 1 ≠ n then none else
  let mut rows : Vector (List (Fin n × ℕ)) n := Vector.replicate n []
  for id in treeIds do
    let edge ← edges[id]?
    if edge.source = edge.target ∨ edge.resistance = 0 then return ← none
    rows := rows.set edge.source ((edge.target, id) :: rows[edge.source])
    rows := rows.set edge.target ((edge.source, id) :: rows[edge.target])
  let mut order := #[root]
  let mut parent : Vector (Option (TreeLayoutArc n)) n := Vector.replicate n none
  for i in [:n] do
    let v ← order[i]?
    let depth := (parent[v].map TreeLayoutArc.depth).getD 0
    for (u, id) in rows[v] do
      if u != root && parent[u].isNone then
        parent := parent.set u (some ⟨v, id, depth + 1⟩)
        order := order.push u
  let mut sizes : Vector ℕ n := Vector.replicate n 1
  let mut heavy : Vector (Option (Fin n)) n := Vector.replicate n none
  for i in [:n - 1] do
    let v ← order[n - 1 - i]?
    let arc ← parent[v]
    let p := arc.parent
    sizes := sizes.set p (sizes[p] + sizes[v])
    if (heavy[p].map fun u => sizes[u]).getD 0 < sizes[v] then
      heavy := heavy.set p (some v)
  let mut work : List (Fin n × Fin n) := [(root, root)]
  let mut head := Vector.replicate n root
  let mut slot := Vector.replicate n 0
  let mut output : Array (Fin n) := Array.mkEmpty n
  for i in [:n] do
    let (v, chain) :: tail := work | return ← none
    work := tail
    head := head.set v chain
    slot := slot.set v i
    output := output.push v
    for (u, _) in rows[v] do
      if (parent[u].map TreeLayoutArc.parent) == some v && heavy[v] != some u then
        work := (u, u) :: work
    if let some u := heavy[v] then
      work := (u, chain) :: work
  return ⟨root, parent, head, slot, output⟩

/-- Return the signed, disjoint intervals of a directed tree path.
Consume one complete heavy chain per unequal-head step. Since
parent edges point up, the source-side sign is positive. -/
def tracePath (layout : HeavyChainLayout n) (source target : Fin n) : Option (List SignedInterval) := do
  let mut u := source
  let mut v := target
  let mut intervals := []
  for _ in [:2 * Nat.log2 n + 1] do
    let a := layout.head[u]
    let b := layout.head[v]
    if a = b then
      if layout.slot[u] < layout.slot[v] then
        return ⟨layout.slot[u] + 1, layout.slot[v] + 1, -1⟩ :: intervals
      else if layout.slot[v] < layout.slot[u] then
        return ⟨layout.slot[v] + 1, layout.slot[u] + 1, 1⟩ :: intervals
      else
        return intervals
    let da := (layout.parent[a].map TreeLayoutArc.depth).getD 0
    let db := (layout.parent[b].map TreeLayoutArc.depth).getD 0
    if db ≤ da then
      intervals := ⟨layout.slot[a], layout.slot[u] + 1, 1⟩ :: intervals
      u := (← layout.parent[a]).parent
    else
      intervals := ⟨layout.slot[b], layout.slot[v] + 1, -1⟩ :: intervals
      v := (← layout.parent[b]).parent
  none

/-- Check the geometric conditions needed by the interval cache on
the actual short interval list. The quadratic check is in the number
of heavy-chain segments, which is capped by `tracePath`. -/
def path (layout : HeavyChainLayout n) (source target : Fin n) : Option (List SignedInterval) := do
  let segments ← tracePath layout source target
  let inside := segments.all (fun s => decide (s.lo < s.hi ∧ s.hi ≤ n))
  let separate := decide (segments.Pairwise (fun s t => s.hi ≤ t.lo ∨ t.hi ≤ s.lo))
  if inside && separate then some segments else none

/-- A returned path stays inside the tree slots and has no repeated
coordinate. The executable check uses interval endpoints alone. -/
theorem path_geometry (layout : HeavyChainLayout n) (u v : Fin n) (segments : List SignedInterval)
    (returned : layout.path u v = some segments) :
    (∀ s ∈ segments, s.lo < s.hi ∧ s.hi ≤ n) ∧
      segments.Pairwise (fun s t => ∀ i, s.hits i → ¬t.hits i) := by
  unfold path at returned
  cases hTrace : tracePath layout u v with
  | none => simp [hTrace] at returned
  | some raw =>
    rw [hTrace] at returned
    change (if (raw.all (fun s => decide (s.lo < s.hi ∧ s.hi ≤ n)) &&
      decide (raw.Pairwise (fun s t => s.hi ≤ t.lo ∨ t.hi ≤ s.lo))) = true
      then some raw else none) = some segments at returned
    split at returned
    · rename_i h
      cases returned
      obtain ⟨inside, separate⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨?_, (of_decide_eq_true separate).imp ?_⟩
      · intro s hs
        exact of_decide_eq_true (List.all_eq_true.mp inside s hs)
      · intro s t separated i hsi hti
        rcases hsi with ⟨h₁, h₂⟩
        rcases hti with ⟨h₃, h₄⟩
        rcases separated with h | h <;> omega
    · contradiction

/-- The chord's own coordinate is supplied after the tree slots.
Traverse the tree part in the direction that closes the circulation. -/
def cycle (layout : HeavyChainLayout n) (edge : LayoutResistor n) (chordSlot : ℕ) :
    Option (List SignedInterval) :=
  if n ≤ chordSlot then
    (layout.path edge.target edge.source).map (fun path => ⟨chordSlot, chordSlot + 1, 1⟩ :: path)
  else none

/-- The cycle emitted by the layout can be used directly as a
disjoint path input to `cacheIntervalCycle_spec`. -/
theorem cycle_disjoint (layout : HeavyChainLayout n) (edge : LayoutResistor n)
    (slot : ℕ) (segments : List SignedInterval) (returned : layout.cycle edge slot = some segments) :
    segments.Pairwise (fun s t => ∀ i, s.hits i → ¬t.hits i) := by
  by_cases slotBound : n ≤ slot
  · cases hPath : layout.path edge.target edge.source with
    | none => simp [cycle, slotBound, hPath] at returned
    | some path =>
      simp only [cycle, ite_eq_left slotBound, hPath, Option.map_some, Option.some.injEq] at returned
      subst segments
      obtain ⟨inside, separate⟩ := layout.path_geometry edge.target edge.source path hPath
      refine List.pairwise_cons.mpr ⟨?_, separate⟩
      intro s hs i hi hsi
      exact (Nat.not_lt_of_ge (Nat.le_trans (inside s hs).2 (Nat.le_trans slotBound hi.1))) hsi.2
  · simp [cycle, slotBound] at returned

/-- A weighted correction layout, with rooted paths for feasible demand
routing and chord slots for cycle corrections. -/
structure SolverLayout (n : ℕ) where
  height : ℕ
  start : WeightedBlockTree height
  vertex : Vector (List SignedInterval) n
  cycles : Array (List SignedInterval)
  chordResistance : Array ℕ
  consistent : start.consistent
  zeroFlow : ∀ a, (start.cellAt a).2 = 0

/-- Construct the weighted block tree from the reordered edge lengths.
Padding slots have zero flow and positive unit resistance. -/
def initializeWeights (resistances : Array ℕ) : (height first : ℕ) → WeightedBlockTree height
  | 0, first => .leaf (resistances[first]?.getD 1) 0
  | height + 1, first =>
    WeightedBlockTree.join 0 (initializeWeights resistances height first)
      (initializeWeights resistances height (first + (1 <<< height)))

/-- Initialization retains the resistance at each forward slot and
starts every physical leaf with zero flow, including padding. -/
theorem initializeWeights_spec (resistances : Array ℕ) (height first : ℕ) :
    (initializeWeights resistances height first).consistent ∧
      ∀ a : BlockLeaf height, (initializeWeights resistances height first).cellAt a =
        (resistances[first + leafOffset false a]?.getD 1, 0) := by
  induction height generalizing first with
  | zero => exact ⟨True.intro, fun _ => rfl⟩
  | succ h ih =>
    refine ⟨WeightedBlockTree.join_consistent 0 _ _ (ih _).1 (ih _).1, ?_⟩
    intro a
    cases head : a 0
    · simp only [initializeWeights, WeightedBlockTree.join, WeightedBlockTree.cellAt, head,
        Bool.false_eq_true, ↓reduceIte, (ih first).2, leafOffset,
        zero_add, add_zero]
    · simp only [initializeWeights, WeightedBlockTree.join, WeightedBlockTree.cellAt, head,
        ↓reduceIte, (ih (first + 2 ^ h)).2, leafOffset, Bool.true_eq_false, Nat.one_shiftLeft,
        add_zero, Nat.add_assoc]

/-- Consume the returned tree IDs and generate weighted storage and
interval inputs belonging to that same resistor table. -/
def prepare (edges : Array (LayoutResistor n)) (root : Fin n) (treeIds : Array ℕ) :
    Option (SolverLayout n) := do
  let layout ← build edges root treeIds
  let mut used := Array.replicate edges.size false
  let mut resistance := Array.mkEmpty (edges.size + 1)
  for v in layout.order do
    match layout.parent[v] with
    | none => resistance := resistance.push 1
    | some arc =>
      let edge ← edges[arc.edgeId]?
      used := used.setIfInBounds arc.edgeId true
      resistance := resistance.push edge.resistance
  let paths ← (Vector.ofFn fun v => layout.path v layout.root).mapM id
  let mut cycles := #[]
  let mut chordResistance := #[]
  for i in [:edges.size] do
    if !(used[i]?.getD false) then
      let edge ← edges[i]?
      if edge.resistance = 0 then return ← none
      let intervals ← layout.cycle edge resistance.size
      cycles := cycles.push intervals
      resistance := resistance.push edge.resistance
      chordResistance := chordResistance.push edge.resistance
  let height := Nat.log2 resistance.size + 1
  return ⟨height, initializeWeights resistance height 0, paths, cycles, chordResistance,
    (initializeWeights_spec resistance height 0).1,
    fun a => congrArg Prod.snd ((initializeWeights_spec resistance height 0).2 a)⟩

end HeavyChainLayout
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

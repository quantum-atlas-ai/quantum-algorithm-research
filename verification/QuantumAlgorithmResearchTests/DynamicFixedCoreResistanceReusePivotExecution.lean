module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CachedVoltageError
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingEliminationTape
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedMatchedStar
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotHistory
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedRoundedOutput
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredSeedRun
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PivotConditionalVariance
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ThreeSolveReadout
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ThreeSolveReadout
meta import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WeightedBlockTree

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped BigOperators MatrixOrder ComplexOrder

example {n m₀ w₀ m w k : ℕ} (hk : 0 < k)
    (original : Fin m₀ → ConductanceEdge (Fin n) w₀)
    (edges : Fin m → ConductanceEdge (Fin n) w) (q : Fin n → Fin k → ℝ) (g : Fin n)
    (L : ℕ) (routes : ∀ s t, ∃ l ≤ L, GroundRoute original s t l)
    (eligible : Finset (Fin n)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hUnit : ∀ z : Fin k → ℝ, edgeEnergy original (fun u => ∑ j, q u j * z j) ≤ ∑ j, z j ^ 2)
    (hTotal : ∀ v ∈ eligible, 0 < ((pivotWeights edges v).map BitVec.toNat).sum)
    (hCap : ∀ v ∈ eligible, ∀ i, starWordWeight (pivotWeights edges v) i *
      referenceResistance original g (pivotNeighbor edges v i) v ≤ τ) :
    ((eligible.card : ℝ)⁻¹) • (∑ v ∈ eligible, (((pivotWeights edges v).length : ℝ) /
      (Fintype.card (StarSeed (pivotWeights edges v)) : ℝ)) •
      (∑ ω, (complexify (normalizedPivotDraw edges q v ω) - normalizedPivotMean edges q v) ^ 2)) ≤
      (2 * τ / (eligible.card : ℝ)) • complexify (normalizedGraphMatrix edges q) :=
  pivot_variance_uniform_original hk original edges q g L routes eligible τ hτ hUnit hTotal hCap

example {n p q : ℕ} (tape : HarmonicTape n) (words : Vector (PackedConductance p q) n)
    (shadow : Vector (FloatPair p) n) (lo hi : ℤ)
    (hLower : -((2 : ℤ) ^ q) ≤ lo - tape.steps) (hUpper : hi < (2 : ℤ) ^ q)
    (hDecode : ∀ i : Fin n, words[i].decode = shadow[i].rounded)
    (hExponent : ∀ i : Fin n, lo ≤ shadow[i].rounded.exponent ∧ shadow[i].rounded.exponent ≤ hi)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l) (hClose : ∀ i : Fin n, shadow[i].close l) :
    (∀ i : Fin tape.finalSize,
      let rounded := (tape.executePacked words).1[i].decode
      let weight := ((tape.execute shadow).1[i].exactWeight : ℝ)
      ConductanceFloat.retention p ^ tape.steps * l * weight ≤ rounded.value ∧ rounded.value ≤ weight) ∧
      (tape.executePacked words).2 = 3 * tape.steps :=
  tape.executePacked_accuracy words shadow lo hi hLower hUpper hDecode hExponent hp l hl hClose

example {h m p k w q n d a : ℕ} (left right : IntervalSolveInput h m p)
    (terminal : IntervalSolveInput h m k) (B : ℕ)
    (hLeft : left.valid B) (hRight : right.valid B) (hTerminal : terminal.valid B)
    (shorted : Fin n → Fin d → BitVec a) (units : ResistanceReadoutScale) (s t : Fin n) (leftCross rightCross : List (CrossWordRow k p w)) (demand : Vector ℤ k)
    (retained active : List (ConductanceEdge (Fin k) w)) :
    let D := 2 * (h + 1) * B
    (installAndReadThree (q := q) left right terminal shorted units s t leftCross rightCross demand retained active).2 ≤
      (3 * m + 2 * p + k) * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) +
      (2 * (h + 1) * D + 2) * (left.tickets.length + right.tickets.length + terminal.tickets.length) +
      (2 * p + 2 * k) * ((h + 1) * D + 2) + 6 * (leftCross.length + rightCross.length) +
      5 * (retained.length + active.length) + (2 * d + 10) :=
  installAndReadThree_bound left right terminal B hLeft hRight hTerminal shorted units s t leftCross rightCross demand retained active

private def bridgeLeaf (a b : Int) : IntervalSolveInput 1 0 2 :=
  ⟨WeightedBlockTree.join 0 (.leaf 1 a) (.leaf 1 b), #v[], [], #v[[⟨0, 1, 1⟩], [⟨1, 2, 1⟩]]⟩

private def terminalTree (r : Nat) : IntervalSolveInput 1 0 2 :=
  ⟨WeightedBlockTree.join 0 (.leaf r 0) (.leaf 1 0), #v[], [], #v[[], [⟨0, 1, 1⟩]]⟩

private def bridgeEmbedding (v : Fin 16) (i : Fin 2) : BitVec 8 :=
  if v.val = i.val then 1 else 0

private def unitReadout : ResistanceReadoutScale :=
  ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩

private def bridgeProbe (s t : Fin 16) (active : List (ConductanceEdge (Fin 2) 8)) : Rat :=
  let cross : List (CrossWordRow 2 2 8) := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩]
  (installAndReadThree (q := 8) (bridgeLeaf 0 0) (bridgeLeaf 1 (-1)) (terminalTree 1)
    bridgeEmbedding unitReadout s t cross cross #v[0, 0] [⟨0, 1, 1⟩] active).1

-- Two unit bridges in series from 0 to 1. Every optional 2–3 edge
-- is behind their common attachment and carries zero current.
#guard (List.range 16).all fun mask =>
  bridgeProbe 0 1 ((List.range 4).filterMap fun i => if mask.testBit i then some ⟨0, 1, 1⟩ else none) == 2
#guard bridgeProbe 0 0 [] == 0

-- Signed terminal projection on a tree. The row adds 2*4 to the
-- second terminal, balancing the supplied ground coordinate -8.
#guard
  let units : ResistanceReadoutScale := ⟨⟨2, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩⟩
  (installAndReadThree (q := 8) (w := 8) (bridgeLeaf 0 4) (bridgeLeaf 0 0) (terminalTree 3)
    (fun (_ : Fin 2) (_ : Fin 0) => (0 : BitVec 8)) units 0 1 [⟨1, 1, 2⟩] []
    #v[-8, 0] [⟨0, 1, 2⟩] []).1 == 1

private def noChords : CachedSolveTapes 0 8 :=
  ⟨.empty, 0, 0, Fin.elim0⟩

-- The randomized entry takes the same chord-free, zero-projection branch.
#guard
  let cross : List (CrossWordRow 2 2 8) := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩]
  (executeRandomThreeSolveReadout (q := 8) (installSolveInput (bridgeLeaf 0 0)).1
    (installSolveInput (bridgeLeaf 1 (-1))).1 (installSolveInput (terminalTree 1)).1
    noChords noChords noChords bridgeEmbedding unitReadout 0 1 cross cross #v[0, 0]
    [⟨0, 1, 1⟩] []).1 == 2

#print axioms referenceResistance_triangle
#print axioms pivot_variance_uniform_original
#print axioms dyadicIntervalCover_spec
#print axioms cacheIntervalCycle_spec
#print axioms solveCachedCycles_spec
#print axioms installedCycleTable_cells
#print axioms routeTerminalWords_flow
#print axioms readTreeWords_refines
#print axioms HarmonicTape.executePacked_accuracy
#print axioms installAndReadThree_bound
#print axioms IndexedPivotGraph.reduce_snapshot
#print axioms IndexedPivotGraph.observedHistory_variance
#print axioms IndexedPivotGraph.observedHistory_ticket_failure
#print axioms runPreparedLayers_failure
#print axioms cachedVoltage_failure
#print axioms executeThreeSolveReadoutWith_accuracy
#print axioms IndexedPivotGraph.drawStar_bag_matched
#print axioms IndexedPivotGraph.unlink_matched_star
#print axioms IndexedPivotGraph.runPrefix_matchesWeights
#print axioms IndexedPivotGraph.reduce_rounded_output_failure

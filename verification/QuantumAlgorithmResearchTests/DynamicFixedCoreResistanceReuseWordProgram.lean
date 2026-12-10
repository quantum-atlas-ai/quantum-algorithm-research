module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CachedResistanceEnergy
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingSchedule
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.PivotSpectralHistory
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ThreeSolveReadout

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped BigOperators MatrixOrder ComplexOrder

example {S : Type} {p q b d : ℕ} (star : S → FloatingStar p q)
    (advance : (s : S) → (Option (star s).Index × Option (star s).Index) → S)
    (good : S → Prop) (initial : S) (hInitial : good initial) (steps M updates : ℕ) (hp : 2 ≤ p)
    (hSize : ∀ s, good s → (star s).degreeTail + 1 ≤ M)
    (hWidth : ∀ s, good s → ticketTotal (star s).rightScores ≤ 2 ^ b)
    (hNonneg : ∀ s, good s → ∀ i, 0 ≤ (star s).exactWeight i)
    (hClose : ∀ s, good s → ∀ i : (star s).Index,
      ConductanceFloat.retention p ^ updates * ((star s).exactWeight i : ℝ) ≤ (star s).words[i].decode.value ∧
        (star s).words[i].decode.value ≤ ((star s).exactWeight i : ℝ))
    (hAgree : ∀ s, good s → ∀ choice, choice.1 = choice.2 → good (advance s choice)) :
    (floatingSchedule (b := b) (d := d) star advance).badChance good steps initial ≤
      (steps : ℝ) * ((2 * (updates : ℝ) + M) / (2 : ℝ) ^ p + (1 / 2 : ℝ) ^ d) :=
  floatingSchedule_uniform_precision star advance good initial hInitial steps M updates hp
    hSize hWidth hNonneg hClose hAgree

example {h m b d : ℕ} {V : Type} [DecidableEq V]
    (G : IntegerCycles (BlockLeaf h) V m) (hm : 0 < m)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Vector (List SignedInterval) m) (chordR : Vector ℕ m)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDirection : ∀ i : Fin m, ∀ a, intervalDirection paths[i] (leafOffset false a) = G.cycle i a)
    (hChord : ∀ i : Fin m, chordR[i] = G.resistance (G.chord i))
    (B height : ℕ) (hCap : m ≤ 2 ^ height) (hB : ∀ i : Fin m, paths[i].length ≤ B)
    (hDis : ∀ i : Fin m, paths[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)
    (hWidth : G.scores.sum ≤ 2 ^ b) (scale : ℕ) (hs : 0 < scale) (s t : V) (hst : s ≠ t)
    (hDemand : G.divergence (decodeFlow scale (cachedCellFlow T)) = Pi.single s 1 - Pi.single t 1)
    (steps : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let R := flowResistance G.divergence G.weight (Pi.single s 1 - Pi.single t 1)
    let total := G.scores.sum
    let reject : ℝ := ((2 ^ b - (2 ^ b / total) * total : ℕ) : ℝ) / (2 ^ b : ℝ)
    let rate := 1 - (1 - reject ^ d) / (total : ℝ)
    seedChance (fun seed : Fin steps → (Fin d → Fin (2 ^ b)) =>
      let tapes j := List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed j i)
      |((installEstimateCachedResistance T paths chordR height steps tapes).1.1 : ℝ) / (scale : ℝ) ^ 2 - R| >
        ε * R) ≤
      (rate ^ steps * flowEnergy G.weight (decodeFlow scale (cachedCellFlow T)) +
        (steps : ℝ) * G.rounding scale) / (ε * R) :=
  installEstimateCachedResistance_dipole G hm T hT paths chordR hRes hDirection hChord B height
    hCap hB hDis hWidth scale hs s t hst hDemand steps ε hε

example {h m b : ℕ} {V : Type} (G : IntegerCycles (BlockLeaf h) V m)
    (T : WeightedBlockTree h) (hT : T.consistent)
    (paths : Vector (List SignedInterval) m) (chordR : Vector ℕ m)
    (hRes : ∀ a, (T.cellAt a).1 = G.resistance a)
    (hDirection : ∀ i : Fin m, ∀ a, intervalDirection paths[i] (leafOffset false a) = G.cycle i a)
    (hChord : ∀ i : Fin m, chordR[i] = G.resistance (G.chord i))
    (B height : ℕ) (hCap : m ≤ 2 ^ height) (hB : ∀ i : Fin m, paths[i].length ≤ B)
    (hDis : ∀ i : Fin m, paths[i].Pairwise fun s t => ∀ j, s.hits j → ¬t.hits j)
    (steps D : ℕ) (tapes : Fin steps → List (BitVec b)) (hTape : ∀ i, (tapes i).length ≤ D) :
    let run := installEstimateCachedResistance T paths chordR height steps tapes
    let B' := 2 * (h + 1) * B
    run.1.2 ≤
      m * ((2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * B + 2) +
      6 * 2 ^ height + steps * (2 * height + 1 + 2 * (h + 1) * B' + 3) + 2 ^ (h + 1) ∧
    (run.2.map List.length).sum ≤ steps * D ∧
    cycleCacheCells (installCycleTable T m (fun i => paths[i])).1 ≤ m * (2 + (h + 3) * B') :=
  installEstimateCachedResistance_resources G T hT paths chordR hRes hDirection hChord B height hCap
    hB hDis steps D tapes hTape

#print axioms conditionalVariance_after_history
#print axioms pivotFactorMatrix_energy
#print axioms coupleFloatingDraw_marginals
#print axioms floatingSchedule_uniform_precision
#print axioms installEstimateCachedResistance_resources
#print axioms installEstimateCachedResistance_dipole
#print axioms installAndReadThree_bound

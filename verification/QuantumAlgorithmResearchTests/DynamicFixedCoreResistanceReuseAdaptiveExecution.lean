module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.AdaptiveSpectral
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BlockCycleExecution
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BreadthTree
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CountedSparseReadout
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ElectricalFlowOptimum
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RationalTicketAlignment

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

example {S Ω : Type} [Fintype Ω] [Nonempty Ω] (k : ℕ) (hk : 0 < k)
    (step : ℕ → S → Ω → S) (initial : S)
    (obs : S → FinMatrix k) (hHerm : ∀ s, (obs s).IsHermitian) (var : ℕ → ℝ)
    (hVar : ∀ i s, (∑ o, centeredTransition step obs i s o ^ 2) ≤
      ((Fintype.card Ω : ℝ) * var i) • (1 : FinMatrix k))
    (t ε : ℝ) (ht : 0 < t) (hTilt : ∀ i s o, |t| * ‖centeredTransition step obs i s o‖ ≤ 1) (d : ℕ) :
    let err (seed : Fin d → Ω) := obs (runSeedLayers step initial d seed) - obs initial -
      accumulatedDrift step obs initial d seed
    seedChance (fun seed : Fin d → Ω => ¬ (-ε) • (1 : FinMatrix k) ≤ err seed ∨
      ¬ err seed ≤ ε • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (t ^ 2 * (∑ i ∈ Finset.range d, var i) - t * ε) :=
  realized_matrix_spectral_failure hk step initial obs hHerm var hVar t ε ht hTilt d

example {V : Type} [DecidableEq V] {w : ℕ} (commands : List (V × List (ℕ × ℕ)))
    (edges : List (CoupledEdge V w)) (m N B : ℕ) (hm : 1 < m)
    (hPrecision : ∀ e ∈ edges, e.close (2 ^ commands.length * m) 1)
    (hReserve : edges.length + B * commands.length ≤ N)
    (hDraws : ∀ c ∈ commands, c.2.length ≤ B) :
    let r := runCoupledElimination commands edges
    (∀ x : V → ℝ,
      let exactEnergy := (r.1.map fun e => (e.ideal : ℝ) * (x e.source - x e.target) ^ 2).sum
      let roundedEnergy := (r.1.map fun e => (e.rounded.toNat : ℝ) * (x e.source - x e.target) ^ 2).sum
      (1 - 1 / (m : ℝ)) ^ commands.length * exactEnergy ≤ roundedEnergy ∧ roundedEnergy ≤ exactEnergy) ∧
    r.2 ≤ commands.length * (N + B * (2 * N + 1) + 1) :=
  ⟨runCoupledElimination_energy commands edges m hm hPrecision,
    runCoupledElimination_reads commands edges m N B hm 1 zero_lt_one hPrecision hReserve hDraws⟩

example {V : Type} {n w b : ℕ} (edges : Fin n → CoupledEdge V w) (s : ℕ) (l : ℝ)
    (hl₁ : l ≤ 1) (h : ∀ i, (edges i).close s l) (d : ℕ)
    (hP : 0 < ticketTotal (rationalTickets (fun i => (edges i).ideal)))
    (hQ : 0 < ticketTotal (fun i => (edges i).rounded.toNat))
    (hb : ticketTotal (rationalTickets (fun i => (edges i).ideal)) *
      ticketTotal (fun i => (edges i).rounded.toNat) ≤ 2 ^ b) :
    let N := ticketTotal (rationalTickets (fun i => (edges i).ideal)) *
      ticketTotal (fun i => (edges i).rounded.toNat)
    let ρ : ℝ := ((2 ^ b - N : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedChance (fun seed : Fin d → Fin (2 ^ b) =>
      let result := coupledWeightDraw edges (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (seed i))
      result.1.1 = none ∨ result.1.2 = none ∨ ticketDisagrees result.1) ≤
      (1 - ρ ^ d) * (1 - l) + ρ ^ d :=
  coupledWeight_failure (b := b) edges s l hl₁ h d hP hQ hb

example {n m w L : ℕ} (edges : Fin m → ConductanceEdge (Fin n) w)
    (g s t : Fin n) (e₀ : Fin m) (hPath : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
    (hst : s ≠ t) (r : Fin m → ℕ) (hr : ∀ e, 0 < r e)
    (scale : ℕ) (hs : 0 < scale) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hm : 0 < (breadthTree edges g e₀ L hPath).collectChords.size) :
    let T := breadthTree edges g e₀ L hPath
    let G := T.integerCycles r hr T.chordAddress T.chordAddress_range
    let start := T.initialTreeFlow scale s t
    let R := flowResistance T.divergence G.weight (Pi.single s 1 - Pi.single t 1)
    seedChance (fun seed : Fin d → Fin G.scores.sum =>
      |(G.readoutNumerator (G.solve start seed) : ℝ) / (scale : ℝ) ^ 2 - R| > ε * R) ≤
      (G.contraction ^ d * flowEnergy G.weight (decodeFlow scale start) +
        G.rounding scale * (G.scores.sum : ℝ)) / (ε * R) := by
  let T := breadthTree edges g e₀ L hPath
  exact rootedSolve_readout T r hr T.chordAddress T.chordAddress_range hm scale hs s t hst d ε hε

example {h : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (blocks : List (BlockAddress h × ℤ)) (norm : ℤ)
    (hNorm : norm = ∑ a, ((T.cellAt a).1 : ℤ) * WeightedBlockTree.blockDirection blocks a ^ 2) :
    let result := T.executeBlockCorrection blocks norm
    result.1.consistent ∧ result.2 ≤ 2 * (h + 1) * blocks.length ∧
      ∀ a, (result.1.cellAt a).1 = (T.cellAt a).1 ∧
        (result.1.cellAt a).2 = stepIntegerCycle (fun a => (T.cellAt a).1) (fun a => (T.cellAt a).2)
          (WeightedBlockTree.blockDirection blocks) a :=
  T.executeBlockCorrection_spec hT blocks norm hNorm

example {k p q w : ℕ} (leftVoltages rightVoltages : Vector (BitVec q) p)
    (leftCross rightCross : List (CrossWordRow k p w)) (initialProjection : Vector ℤ k)
    (finalVoltages : Vector (BitVec q) k)
    (retained active : List (ConductanceEdge (Fin k) w)) (numerator : ℤ) :
    let r := executeSparseReadout leftVoltages rightVoltages leftCross rightCross
      initialProjection finalVoltages retained active numerator
    (∀ j : Fin k, r.1.1[j.val] = initialProjection[j.val] +
      (leftCross.map fun row => if j = row.terminal then (row.conductance.toNat : ℤ) *
        leftVoltages[row.interior].toInt else 0).sum +
      (rightCross.map fun row => if j = row.terminal then (row.conductance.toNat : ℤ) *
        rightVoltages[row.interior].toInt else 0).sum) ∧
      r.2 = 6 * (leftCross.length + rightCross.length) + 5 * (retained.length + active.length) := by
  have h := executeSparseReadout_spec leftVoltages rightVoltages leftCross rightCross
    initialProjection finalVoltages retained active numerator
  exact ⟨h.1, h.2.2⟩

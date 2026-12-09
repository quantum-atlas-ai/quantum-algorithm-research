module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.HardMatrixAccess
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.HardSpectrumTail

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The hard-family lower bound on a circuit that calls the original coherent
XOR point-query oracle and measures all output coordinates.
-/

@[expose] public section

open ExplicitQLS
open ExplicitQLS.SparseHardFamily
open ExplicitQLS.HardMatrixAccess
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.ExplicitQLSMatrixQueries

/-- A circuit meeting the solution contract on the spectrally valid hard
inputs has a lower bound on its original matrix point calls, if the stated
bad-spectrum cardinality and signal bounds hold. -/
theorem originalMatrixQueryBudget {blocks m low high width : ℕ}
    [Nonempty (Input blocks m low high)] (hblocks : 0 < blocks)
    (hl : low < high) (hs : high + low = m)
    {I : Type} [Fintype I] [DecidableEq I]
    (request : I → Request blocks m) (location : Option (Coordinate blocks m) → Reg width)
    (value : BitVec 2 → Reg width)
    (C : Circuit (I × Reg width)) (hC : IsUnitaryCircuit C)
    (start : QState (I × Reg width)) (hstart : Normalized start)
    (output : I × Reg width → (Index blocks m → ℝ) × (Index blocks m → ℝ))
    (a c gamma ε t : ℝ) (ha : 0 < a) (hc : 0 < c) (hg : 0 < gamma) (ht : 0 ≤ t)
    (hlo : c ≤ a * (1 - t)) (hhi : a * (1 + t) ≤ 1)
    (hscale : ε ^ 2 ≤ c ^ 2 * (signal blocks m low high a gamma) ^ 2 * (blocks * m : ℕ) / 64)
    (htail : 64 * (∑ b : Fin blocks, (Finset.univ.filter (fun x : Input blocks m low high =>
      ∃ u : Fin m → ℝ, t ^ 2 * ∑ i, (u i) ^ 2 < ∑ i, (HardReadout.mulWithinBlock x gamma b u i) ^ 2)).card)
      ≤ Fintype.card (Input blocks m low high))
    (hsolver : ∀ x : Input blocks m low high, HardReadout.spectrum a c (signBlock x gamma) →
      2 / 3 ≤ QueryProgress.outcomeMass (Run (xorOracle (answer location value x ∘ request)) C start)
        (fun p => HardReadout.succeeds ε (triangularSolution a (signBlock x gamma)
          (bottomRhs blocks m)) (output p))) :
    blocks * m * high ≤ 64 * QueryCount C * (high - low) := by
  have hbad := (Nat.mul_le_mul_left 64 (HardReadout.spectral_tail_le_block_tails
    (blocks := blocks) (m := m) (low := low) (high := high) a c gamma t ha.le hc.le ht hlo hhi)).trans htail
  have hb := matrix_query_budget hblocks hl hs (fun p : I × Reg width => request p.1)
    location value (fun p word => answerParity p.2 word) (fourierize C)
    (fourierize_unitary C hC) start hstart output a c gamma ε ha hc hg hscale hbad (by
      intro x hx
      rw [show QueryProgress.oracle (accessPhase (fun p : I × Reg width => request p.1)
          location value (fun p word => answerParity p.2 word)) x =
          QueryProgress.oracle (fun (_ : Unit) (p : I × Reg width) =>
            answerParity p.2 ((answer location value x ∘ request) p.1)) () by rfl,
        fourierize_run]
      exact hsolver x hx)
  simpa only [fourierize_queryCount] using hb

/-- The original coherent matrix-query bound in the fixed-weight regime.
The scalar size condition consumes the proved block concentration, without
assuming a good-input fraction or a terminal sign-error bound. -/
theorem concentratedMatrixQueryBudget {blocks m low high width : ℕ}
    [Nonempty (Input blocks m low high)] (hblocks : 0 < blocks)
    (hl : low < high) (hs : high + low = m)
    {I : Type} [Fintype I] [DecidableEq I]
    (request : I → Request blocks m) (location : Option (Coordinate blocks m) → Reg width)
    (value : BitVec 2 → Reg width)
    (C : Circuit (I × Reg width)) (hC : IsUnitaryCircuit C)
    (start : QState (I × Reg width)) (hstart : Normalized start)
    (output : I × Reg width → (Index blocks m → ℝ) × (Index blocks m → ℝ))
    (a c gamma ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hg : 0 < gamma)
    (hlo : c ≤ a * (1 - 13 * gamma)) (hhi : a * (1 + 13 * gamma) ≤ 1)
    (hgap : ((high - low : ℕ) : ℝ) ≤ Real.sqrt m)
    (hsize : 2 * (blocks : ℝ) * Real.exp (-4 * (m : ℝ)) ≤ 1 / 64)
    (hscale : ε ^ 2 ≤ c ^ 2 * (signal blocks m low high a gamma) ^ 2 * (blocks * m : ℕ) / 64)
    (hsolver : ∀ x : Input blocks m low high, HardReadout.spectrum a c (signBlock x gamma) →
      2 / 3 ≤ QueryProgress.outcomeMass (Run (xorOracle (answer location value x ∘ request)) C start)
        (fun p => HardReadout.succeeds ε (triangularSolution a (signBlock x gamma)
          (bottomRhs blocks m)) (output p))) :
    blocks * m * high ≤ 64 * QueryCount C * (high - low) := by
  have htail := HardSpectrumTail.signBlock_tail_budget (blocks := blocks)
    (show 0 < m by omega) hl hs hgap gamma hg.le hsize
  exact originalMatrixQueryBudget hblocks hl hs request location value C hC start hstart output
    a c gamma ε (13 * gamma) ha hc hg (by positivity) hlo hhi hscale htail hsolver

#print axioms FixedWeightMoments.mean
#print axioms FixedWeightMoments.mean_contains_le
#print axioms FixedWeightMoments.mean_product_le
#print axioms FixedWeightMoments.centered
#print axioms FixedWeightMoments.mean_exp_nonneg_coefficients
#print axioms FixedWeightMoments.mean_exp_centered
#print axioms FixedWeightBlock.inputMean
#print axioms FixedWeightBlock.input_exp_centered
#print axioms FixedWeightBlock.centeredEntry
#print axioms FixedWeightBlock.bilinear
#print axioms FixedWeightBlock.bilinear_mgf
#print axioms FixedWeightBlock.bilinear_tail
#print axioms HardSpectrumTail.BlockVector
#print axioms HardSpectrumTail.centeredOp
#print axioms HardSpectrumTail.centeredOp_inner
#print axioms HardSpectrumTail.centered_spectral_tail
#print axioms HardSpectrumTail.signBlock_norm_of_centered
#print axioms HardSpectrumTail.signBlock_tail
#print axioms HardSpectrumTail.signBlock_tail_budget
#print axioms concentratedMatrixQueryBudget
#print axioms ExplicitQLS.countElements
#print axioms ExplicitQLS.countElements_eq_card
#print axioms CartesianHardGraph.edge_error_sum
#print axioms CartesianHardGraph.row_error_sum_eq_expected_count
#print axioms CartesianHardGraph.edge_card
#print axioms HardReadout.sqNorm
#print axioms HardReadout.spectrum
#print axioms HardReadout.spectrum_of_offDiagonal_bound
#print axioms HardReadout.mulWithinBlock
#print axioms HardReadout.spectrum_of_block_bounds
#print axioms HardReadout.spectral_tail_le_block_tails
#print axioms HardReadout.rhs_sqNorm
#print axioms HardReadout.succeeds
#print axioms HardReadout.wrong_rows_of_success
#print axioms HardReadout.mean_error_of_spectral_tail
#print axioms HardMatrixAccess.Coordinate
#print axioms HardMatrixAccess.Request
#print axioms HardMatrixAccess.rowSlot
#print axioms HardMatrixAccess.columnSlot
#print axioms HardMatrixAccess.signAddress
#print axioms HardMatrixAccess.baseTag
#print axioms HardMatrixAccess.valueTag_from_address
#print axioms HardMatrixAccess.decodedMatrix_mul
#print axioms HardMatrixAccess.rowSlot_support
#print axioms HardMatrixAccess.columnSlot_support
#print axioms HardMatrixAccess.answer
#print axioms HardMatrixAccess.accessPhase
#print axioms HardMatrixAccess.publicPhase
#print axioms HardMatrixAccess.binaryAddress
#print axioms HardMatrixAccess.accessPhase_factor
#print axioms HardMatrixAccess.answerXor
#print axioms HardMatrixAccess.answerParity
#print axioms HardMatrixAccess.hadamard_after_answerXor
#print axioms HardMatrixAccess.xorBasis
#print axioms HardMatrixAccess.xorOracle
#print axioms HardMatrixAccess.answerFourier
#print axioms HardMatrixAccess.xorOracle_eq_fourier_phase
#print axioms HardMatrixAccess.fourierize
#print axioms HardMatrixAccess.fourierize_queryCount
#print axioms HardMatrixAccess.fourierize_unitary
#print axioms HardMatrixAccess.fourierize_run
#print axioms HardMatrixAccess.compile
#print axioms HardMatrixAccess.compile_queryCount
#print axioms HardMatrixAccess.compile_unitary
#print axioms HardMatrixAccess.compile_run
#print axioms HardMatrixAccess.matrix_query_budget
#print axioms originalMatrixQueryBudget

end QuantumAlgorithmResearchTests.ExplicitQLSMatrixQueries

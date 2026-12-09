module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATReduction
public import Qatlib.Foundations.OperatorErrors.OperatorError
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.Abel

/-!

# Trace distance and synthesized SAT readout
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public noncomputable section

open scoped Matrix BigOperators Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace SumQLSSat

open SumQLSRound2 (columnMass rowProjection)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The computational-basis outcome law of a density matrix. -/
def basisLaw (ρ : Matrix I I ℂ) (i : I) : ℝ := (ρ i i).re

/-- The output density matrix of a unitary on a named register. -/
def conjugate (D ρ : Matrix I I ℂ) : Matrix I I ℂ := D * ρ * Dᴴ

/-- Measuring a finite event costs at most the trace distance between the states. -/
theorem event_sub_le_traceDistance (ρ σ : Matrix I I ℂ) (ht : ρ.trace = σ.trace)
    (e : Finset I) :
    (∑ i ∈ e, basisLaw ρ i) - (∑ i ∈ e, basisLaw σ i) ≤ (ρ - σ).traceNorm / 2 := by
  let X := ρ - σ
  let S : Matrix I I ℂ := Matrix.diagonal fun i => if i ∈ e then 1 else -1
  have hS : S.Isometry := by
    change Sᴴ * S = 1
    simp only [S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ e <;> simp [hi]
    · simp [h]
  have htX : X.trace = 0 := by simp [X, ht]
  have htrace : (S * X).trace = 2 * ∑ i ∈ e, X i i := by
    have h (i : I) : (if i ∈ e then (1 : ℂ) else -1) * X i i =
        2 * (if i ∈ e then X i i else 0) - X i i := by split <;> simp; ring
    change (∑ i, (S * X) i i) = _
    simp only [S, Matrix.diagonal_mul, h, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [show (∑ i, X i i) = X.trace by rfl, htX, sub_zero]
  have hb := Matrix.abs_trace_le_traceNorm (S * X)
  rw [Matrix.traceNorm_isometry_left (by convert! hS using 1), htrace] at hb
  have hr := (Complex.abs_re_le_norm (2 * ∑ i ∈ e, X i i)).trans hb
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_sum, X, Matrix.sub_apply, Complex.sub_re, Finset.sum_sub_distrib] at hr
  have hd := (le_abs_self _).trans hr
  unfold basisLaw
  linarith

/-- Unitary conjugation preserves the trace and positivity of the input density matrix. -/
theorem conjugate_density (D ρ : Matrix I I ℂ) (hD : Dᴴ * D = 1)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (conjugate D ρ).PosSemidef ∧ (conjugate D ρ).trace = 1 := by
  refine ⟨hp.mul_mul_conjTranspose_same D, ?_⟩
  rw [conjugate, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hD, Matrix.one_mul, ht]

omit [DecidableEq I] in
/-- The computational-basis measurement of a density matrix has nonnegative masses summing to one. -/
theorem basisLaw_density (ρ : Matrix I I ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∀ i, 0 ≤ basisLaw ρ i) ∧ ∑ i, basisLaw ρ i = 1 := by
  refine ⟨fun i => (RCLike.nonneg_iff.mp (hp.diag_nonneg (i := i))).1, ?_⟩
  simpa [Matrix.trace, basisLaw, Complex.re_sum] using congrArg Complex.re ht

/-- A unitary implementation error in Euclidean operator norm bounds the output trace distance. -/
theorem conjugate_traceDistance_le (D E ρ : Matrix I I ℂ)
    (hD : Dᴴ * D = 1) (hE : Eᴴ * E = 1) (hρ : ρ.traceNorm = 1) :
    (conjugate D ρ - conjugate E ρ).traceNorm / 2 ≤ ‖D - E‖ := by
  have hnormD : ‖Dᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one (Matrix.mem_unitaryGroup_iff'.2 hD)
  have hnormE : ‖E‖ ≤ 1 := l2_norm_unitary_le_one (Matrix.mem_unitaryGroup_iff'.2 hE)
  have hsplit : conjugate D ρ - conjugate E ρ =
      (D - E) * (ρ * Dᴴ) + E * (ρ * (D - E)ᴴ) := by
    simp only [conjugate, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  have hleft : ((D - E) * (ρ * Dᴴ)).traceNorm ≤ ‖D - E‖ := calc
    _ ≤ ‖D - E‖ * (ρ * Dᴴ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ ‖D - E‖ * (ρ.traceNorm * ‖Dᴴ‖) :=
      mul_le_mul_of_nonneg_left (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _) (norm_nonneg _)
    _ ≤ _ := by rw [hρ, one_mul]; simpa using mul_le_mul_of_nonneg_left hnormD (norm_nonneg (D - E))
  have hright : (E * (ρ * (D - E)ᴴ)).traceNorm ≤ ‖D - E‖ := calc
    _ ≤ ‖E‖ * (ρ * (D - E)ᴴ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ ‖E‖ * (ρ.traceNorm * ‖(D - E)ᴴ‖) :=
      mul_le_mul_of_nonneg_left (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [hρ, one_mul, Matrix.l2_opNorm_conjTranspose]
      simpa using mul_le_mul_of_nonneg_right hnormE (norm_nonneg (D - E))
  linarith [Matrix.traceNorm_add_le ((D - E) * (ρ * Dᴴ)) (E * (ρ * (D - E)ᴴ))]

/-- The pure density matrix of the normalized direction of a nonzero lift column. -/
def liftDensity (y : Matrix I (Fin 1) ℂ) : Matrix I I ℂ :=
  ((columnMass y : ℂ)⁻¹) • (y * yᴴ)

omit [DecidableEq I] in
/-- The ideal lift density has unit trace. -/
theorem liftDensity_trace (y : Matrix I (Fin 1) ℂ) (hy : 0 < columnMass y) :
    (liftDensity y).trace = 1 := by
  have h : (y * yᴴ).trace = (columnMass y : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, columnMass,
      Complex.mul_conj, Complex.ofReal_sum]
  rw [liftDensity, Matrix.trace_smul, h, smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast ne_of_gt hy

/-- Conjugating the normalized lift by the exact decoder gives the original Born law. -/
theorem basisLaw_exactDecoder {n m : ℕ} (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
    basisLaw (conjugate (decoder U) (liftDensity y)) = decodedLaw U y := by
  funext i
  rw [basisLaw, conjugate, liftDensity, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc (decoder U) y yᴴ, Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
  let z := decoder U * y
  change ((((columnMass y : ℂ)⁻¹) • (z * zᴴ)) i i).re = _
  have hh : (z * zᴴ) i i = (Complex.normSq (z i 0) : ℂ) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj]
  rw [Matrix.smul_apply, smul_eq_mul, hh, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  simp only [decodedLaw, z, div_eq_inv_mul]

/-- At the prescribed dyadic accuracy the preparation error fits the readout budget. -/
theorem tolerance_le_readout (n m : ℕ) : tolerance n m ≤ 1 / 64 := by
  unfold tolerance scale
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

/-- A prepared density matrix within the stated trace distance, followed by an operator-norm
approximation to the specified decoder, satisfies the SAT verification probabilities. -/
theorem verified_sat_density {n m : ℕ} (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hex : ∃ s, Satisfies F s)
    (hrow : 1 / 4 ≤ columnMass
      (rowProjection (factor F (shift n m) U) (inverse F (shift n m)) * y) / columnMass y)
    (herr : columnNorm (inverse F (shift n m) * (factor F (shift n m) U * y - rhs n)) ≤
      tolerance n m * columnNorm (inverse F (shift n m) * rhs n))
    (ρ E : Matrix (Fin m × Assignment n) (Fin m × Assignment n) ℂ)
    (hρp : ρ.PosSemidef) (hρt : ρ.trace = 1)
    (hprep : (liftDensity y - ρ).traceNorm / 2 ≤ tolerance n m)
    (hE : Eᴴ * E = 1) (hdecode : ‖decoder U - E‖ ≤ 1 / 64) :
    1 / 5 < accept F (basisLaw (conjugate E ρ)) ∧
      2 / 3 < acceptFive F (basisLaw (conjugate E ρ)) := by
  let D := decoder U
  have hD : Dᴴ * D = 1 := (decoder_unitary U hU).2
  have ht (X : Matrix (Fin m × Assignment n) (Fin m × Assignment n) ℂ) :
      (conjugate D X).trace = X.trace := by
    rw [conjugate, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hD, Matrix.one_mul]
  have hDi : D.Isometry := hD
  have hp : (conjugate D (liftDensity y) - conjugate D ρ).traceNorm / 2 ≤ 1 / 64 := by
    rw [conjugate, conjugate, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.traceNorm_isometry_right (u := D) (by convert! hDi using 1),
      Matrix.traceNorm_isometry_left (u := D) (by convert! hDi using 1)]
    exact hprep.trans (tolerance_le_readout n m)
  have hρn : ρ.traceNorm = 1 := by
    simpa [hρt] using congrArg Complex.re hρp.traceNorm_eq_trace
  have hd := (conjugate_traceDistance_le D E ρ hD hE hρn).trans hdecode
  have ha := conjugate_density E ρ hE hρp hρt
  obtain ⟨hn, hs⟩ := basisLaw_density _ ha.1 ha.2
  refine verified_sat_success F hm U hU y hy hex hrow herr (basisLaw (conjugate D ρ))
    (basisLaw (conjugate E ρ)) hn hs ?_ ?_
  · intro e
    rw [← basisLaw_exactDecoder U y]
    exact (event_sub_le_traceDistance _ _ (by rw [ht, ht, liftDensity_trace y hy, hρt]) e).trans hp
  · intro e
    exact (event_sub_le_traceDistance _ _ (by rw [ht, hρt, ha.2]) e).trans hd

end SumQLSSat

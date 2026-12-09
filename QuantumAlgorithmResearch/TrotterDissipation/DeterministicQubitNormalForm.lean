module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrixModel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Qatlib.Foundations.PureStateMath.MixedState

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-! Sorted singular-value normal form using the actual Euclidean condition number. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem unitary_diagonal_norm (U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (d : Fin 2 → ℂ) :
    ‖U.val * Matrix.diagonal d * V.valᴴ‖ = ‖d‖ := by
  change ‖(U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d *
    (star V : Matrix.unitaryGroup (Fin 2) ℂ)‖ = ‖d‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

private theorem diagonal_pair_norm (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖(![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ)‖ = b := by
  have hb : 0 ≤ b := ha.trans hab
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro i
    fin_cases i
    · simpa [Complex.norm_real, abs_of_nonneg ha] using hab
    · simp [Complex.norm_real, abs_of_nonneg hb]
  · have h := norm_le_pi_norm (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) (1 : Fin 2)
    simpa [Complex.norm_real, abs_of_nonneg hb] using h

private def swapUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩

private theorem swap_diagonal (a b : ℂ) :
    swapUnitary.val * Matrix.diagonal ![a, b] * swapUnitary.valᴴ =
      Matrix.diagonal ![b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapUnitary, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal,
      Matrix.vecHead, Matrix.vecTail]

private theorem exists_positive_diagonal (M : Operator 2) (hM : IsUnit M) :
    ∃ (a b : ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      0 < a ∧ 0 < b ∧ M = U.val * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * V.valᴴ := by
  let hH : (Mᴴ * M).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self M.conjTranspose
  let s : Fin 2 → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  obtain ⟨U, V, hdecomp⟩ := Matrix.exists_svd_sqrt_eigenvalues M
  have hd : M = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ := hdecomp
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hV : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  have hdback : Matrix.diagonal (fun i => (s i : ℂ)) = U.valᴴ * M * V.val := by
    rw [hd]
    simp only [Matrix.mul_assoc]
    rw [hV, Matrix.mul_one,
      ← Matrix.mul_assoc U.valᴴ U.val, hU, Matrix.one_mul]
  have hunit : IsUnit (Matrix.diagonal (fun i => (s i : ℂ))) := by
    rw [hdback]
    exact ((Unitary.isUnit_coe (U := star U)).mul hM).mul
      (Unitary.isUnit_coe (U := V))
  have hsunit (i : Fin 2) : IsUnit (s i : ℂ) :=
    (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hunit)) i
  have hspos (i : Fin 2) : 0 < s i := by
    have hne : s i ≠ 0 := by exact_mod_cast (hsunit i).ne_zero
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  refine ⟨s 0, s 1, U, V, hspos 0, hspos 1, ?_⟩
  have heq : (fun i => (s i : ℂ)) = ![(s 0 : ℂ), (s 1 : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at hd

private theorem exists_sorted_positive_diagonal (M : Operator 2) (hM : IsUnit M) :
    ∃ (a b : ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      0 < a ∧ a ≤ b ∧ M = U.val * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * V.valᴴ := by
  obtain ⟨a, b, U, V, ha, hb, hd⟩ := exists_positive_diagonal M hM
  by_cases hab : a ≤ b
  · exact ⟨a, b, U, V, ha, hab, hd⟩
  · refine ⟨b, a, U * swapUnitary, V * swapUnitary, hb, (le_of_not_ge hab), ?_⟩
    rw [← swap_diagonal (b : ℂ) (a : ℂ)] at hd
    simpa only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hd

private theorem diagonal_pair_norm_left (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    ‖(![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ)‖ = a := by
  have ha : 0 ≤ a := hb.trans hba
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ha).mpr
    intro i
    fin_cases i
    · simp [Complex.norm_real, abs_of_nonneg ha]
    · simpa [Complex.norm_real, abs_of_nonneg hb] using hba
  · have h := norm_le_pi_norm (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) (0 : Fin 2)
    simpa [Complex.norm_real, abs_of_nonneg ha] using h

private theorem diagonal_pair_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)])⁻¹ =
      Matrix.diagonal ![((a⁻¹ : ℝ) : ℂ), ((b⁻¹ : ℝ) : ℂ)] := by
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hane, hbne]

private theorem sorted_diagonal_condition (M : Operator 2) (a b : ℝ)
    (U V : Matrix.unitaryGroup (Fin 2) ℂ) (ha : 0 < a) (hab : a ≤ b)
    (hd : M = U.val * Matrix.diagonal ![(a : ℂ), (b : ℂ)] * V.valᴴ) :
    euclideanConditionNumber M = b / a := by
  have hb : 0 < b := ha.trans_le hab
  have hUinv : U.val⁻¹ = U.valᴴ :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)
  have hVinv : (V.valᴴ)⁻¹ = V.val :=
    Matrix.inv_eq_left_inv (Unitary.coe_mul_star_self V)
  have hinv : M⁻¹ = V.val *
      Matrix.diagonal ![((a⁻¹ : ℝ) : ℂ), ((b⁻¹ : ℝ) : ℂ)] * U.valᴴ := by
    rw [hd, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUinv, hVinv,
      diagonal_pair_inv a b ha hb, Matrix.mul_assoc]
  have hn : ‖M‖ = b := by
    rw [hd, unitary_diagonal_norm, diagonal_pair_norm a b ha.le hab]
  have hni : ‖M⁻¹‖ = a⁻¹ := by
    rw [hinv, unitary_diagonal_norm]
    exact diagonal_pair_norm_left (a⁻¹) (b⁻¹) (inv_nonneg.mpr hb.le)
      ((inv_le_inv₀ hb ha).mpr hab)
  unfold euclideanConditionNumber
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, hn, hni]
  rfl

/-- Every invertible complex qubit matrix has a scaled sorted diagonal form,
with its parameter equal to the actual Euclidean operator condition number. -/
theorem matrix_scaled_diagonal_normal_form : MatrixScaledDiagonalSpecification := by
  intro M hM
  obtain ⟨a, b, U, V, ha, hab, hd⟩ := exists_sorted_positive_diagonal M hM
  have hc : euclideanConditionNumber M = b / a :=
    sorted_diagonal_condition M a b U V ha hab hd
  refine ⟨?_, a, U, V, ha, ?_⟩
  · rw [hc]
    exact (le_div_iff₀ ha).mpr (by simpa using hab)
  · rw [hc, hd, DeterministicQubitFamily.targetMatrix]
    have hdiag : Matrix.diagonal ![(a : ℂ), (b : ℂ)] =
        (a : ℂ) • Matrix.diagonal ![1, ((b / a : ℝ) : ℂ)] := by
      have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hane, mul_div_cancel₀]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix

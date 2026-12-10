module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDilationData
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
/-! # Explicit scalar-root completion, with no positive-defect assumption -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- For Gaussian-rational a the only root argument is rational; a norm oracle is unnecessary. -/
theorem binomial_scalar_residual_normSq (a : ℂ) :
    binomialScalarResidual a = Real.sqrt (1-Complex.normSq a) := by
  simp only [binomialScalarResidual, Complex.normSq_eq_norm_sq]

private theorem residual_sq (a : ℂ) (ha : ‖a‖ ≤ 1) :
    (binomialScalarResidual a : ℂ)^2 = 1 - star a*a := by
  have hr := Real.sq_sqrt (by nlinarith [norm_nonneg a] : 0 ≤ 1-‖a‖^2)
  have hc : (binomialScalarResidual a : ℂ)^2 = ((1-‖a‖^2 : ℝ) : ℂ) := by
    exact_mod_cast hr
  rw [hc]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

/-- A scalar Julia block is unitary even for a saturated scalar. -/
theorem binomial_scalar_dilation_unitary (a : ℂ) (ha : ‖a‖ ≤ 1) :
    binomialScalarDilation a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h := residual_sq a ha
  simp only [Complex.star_def] at h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialScalarDilation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

/-- Division by a vanishing defect is harmless: the guard forces d=0 there. -/
theorem binomial_coupling (t : ℝ) (d : ℂ) (hd : t^2+‖d‖ ≤ 1) :
    ‖binomialCoupling t d‖ ≤ 1 ∧
    (binomialResidual t : ℂ)^2 * binomialCoupling t d = d := by
  have hq : 0 ≤ 1-t^2 := by nlinarith [norm_nonneg d]
  have hs : binomialResidual t ^ 2 = 1-t^2 := Real.sq_sqrt hq
  by_cases hz : 1-t^2 = 0
  · have hdz : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
    simp [hdz, binomialCoupling]
  · have hp : 0 < 1-t^2 := lt_of_le_of_ne hq (Ne.symm hz)
    constructor
    · rw [binomialCoupling, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      exact (div_le_one hp).2 (by linarith only [hd])
    · have hs' : (binomialResidual t : ℂ)^2 = ((1-t^2 : ℝ) : ℂ) := by exact_mod_cast hs
      have hn : ((1-t^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
      rw [hs', binomialCoupling]
      field_simp

private theorem rotation_equation (t : ℝ) (ht : t^2 ≤ 1) :
    (binomialResidual t : ℂ)^2 + (t : ℂ)^2 = 1 := by
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)
  have hr : binomialResidual t ^ 2 + t^2 = 1 := by dsimp [binomialResidual]; linarith
  exact_mod_cast hr

private theorem left_unitary (t : ℝ) (ht : t^2 ≤ 1) :
    binomialPairLeft t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h := rotation_equation t ht
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialPairLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

private theorem right_unitary (t : ℝ) (ht : t^2 ≤ 1) :
    binomialPairRight t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h := rotation_equation t ht
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialPairRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

private theorem middle_unitary (t : ℝ) (d : ℂ) (hd : t^2+‖d‖ ≤ 1) :
    binomialPairMiddle t d ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h := residual_sq (binomialCoupling t d) (binomial_coupling t d hd).1
  simp only [Complex.star_def] at h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialPairMiddle, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

/-- G71: three explicit factors give the requested pair, including singular endpoints. -/
theorem binomial_pair_dilation (t : ℝ) (d : ℂ) (_ht : 0 ≤ t) (hd : t^2+‖d‖ ≤ 1) :
    binomialPairDilation t d ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    (binomialPairDilation t d).submatrix (Fin.castAdd 2) (Fin.castAdd 2) =
      !![0,(t : ℂ); (t : ℂ),d] := by
  have ht : t^2 ≤ 1 := by nlinarith [norm_nonneg d]
  refine ⟨(Matrix.unitaryGroup (Fin 4) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 4) ℂ).mul_mem (left_unitary t ht) (middle_unitary t d hd))
    (right_unitary t ht), ?_⟩
  have h := (binomial_coupling t d hd).2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialPairDilation, binomialPairLeft, binomialPairRight,
      binomialPairMiddle, Matrix.submatrix_apply]
  linear_combination h

end QuantumAlgorithmResearch.MultivarNorm

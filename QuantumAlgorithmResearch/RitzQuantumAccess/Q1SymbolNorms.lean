import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedConsumer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Uniform operator bounds for the actual signed Q1 Ritz blocks

The Schur inverse bound follows from the proved complex quadratic lower bound,
not from a spectral or inverse-norm assumption. The actual coupling row and
Ritz lift then give the dimensionless correction bound. These statements do
not yet identify an all-frequency grid correction or implement quantum access.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem q1_matrix_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : n → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

/-- The actual Schur inverse has a uniform L2 operator bound on every signed
nonzero coarse mode. Invertibility and coercivity are proved dependencies. -/
theorem q1_symbol_schur_inverse_norm (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    ‖(q1SymbolSchur c₁ c₂)⁻¹‖ ≤ (1 / 3 : ℝ) := by
  have hinv := (q1_symbol_schur_inverse_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne).1
  refine q1_matrix_norm_le _ (1 / 3) (by norm_num) fun v => ?_
  let z : Fin 3 → ℂ := (q1SymbolSchur c₁ c₂)⁻¹ *ᵥ v
  have hSz : q1SymbolSchur c₁ c₂ *ᵥ z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i, Complex.normSq (z i) := by
    simpa only [Complex.normSq_eq_norm_sq] using
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 3)))
  have hl := q1_symbol_schur_lower_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne z
  rw [hSz, ← hsq] at hl
  have hcs : (dotProduct (star z) v).re ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ)
      (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
    exact h
  have hp : ‖WithLp.toLp 2 z‖ * (3 * ‖WithLp.toLp 2 z‖) ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by
    nlinarith [hl.trans hcs]
  change ‖WithLp.toLp 2 z‖ ≤ (1 / 3 : ℝ) * ‖WithLp.toLp 2 v‖
  by_cases hz : ‖WithLp.toLp 2 z‖ = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  · have hzpos : 0 < ‖WithLp.toLp 2 z‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hbound := (mul_le_mul_iff_right₀ hzpos).mp hp
    linarith

private theorem q1_row_norm_sq (C : Matrix (Fin 1) (Fin 3) ℂ) (a b : ℝ)
    (hC : C = fun _ => ![(a : ℂ), (b : ℂ), 0]) :
    ‖C‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hCC : C * Cᴴ = (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    change (∑ k : Fin 3, C i k * star (C j k)) = _
    fin_cases i
    fin_cases j
    subst C
    simp [Fin.sum_univ_three,
      Matrix.smul_apply, pow_two]
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self Cᴴ
  rw [Matrix.conjTranspose_conjTranspose, hCC, norm_smul, CStarRing.norm_one,
    mul_one, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    Matrix.l2_opNorm_conjTranspose] at hnorm
  nlinarith only [hnorm]

private theorem q1_symbol_lift_gram (c₁ c₂ : ℝ) :
    (q1SymbolRitzLift c₁ c₂)ᴴ * q1SymbolRitzLift c₁ c₂ =
      1 + (q1SymbolCoupling c₁ c₂)ᴴ * q1SymbolCoupling c₁ c₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, q1SymbolRitzLift, q1DetailIndex,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The actual Ritz lift has norm at most two, using its Gram identity and
signed coupling bound rather than a supplied frame-norm assumption. -/
theorem q1_symbol_ritz_lift_norm (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    ‖q1SymbolRitzLift c₁ c₂‖ ≤ (2 : ℝ) := by
  have hb := q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  have hC : ‖q1SymbolCoupling c₁ c₂‖ ^ 2 ≤ 3 := by
    rw [q1_row_norm_sq (q1SymbolCoupling c₁ c₂) _ _ rfl]
    exact hb.2.2.2
  have hJ : ‖q1SymbolRitzLift c₁ c₂‖ ^ 2 ≤ 1 + ‖q1SymbolCoupling c₁ c₂‖ ^ 2 := by
    calc
      ‖q1SymbolRitzLift c₁ c₂‖ ^ 2 =
          ‖(q1SymbolRitzLift c₁ c₂)ᴴ * q1SymbolRitzLift c₁ c₂‖ := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ = ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) +
          (q1SymbolCoupling c₁ c₂)ᴴ * q1SymbolCoupling c₁ c₂‖ := by
        rw [q1_symbol_lift_gram]
      _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ +
          ‖(q1SymbolCoupling c₁ c₂)ᴴ * q1SymbolCoupling c₁ c₂‖ := norm_add_le _ _
      _ = 1 + ‖q1SymbolCoupling c₁ c₂‖ ^ 2 := by
        rw [CStarRing.norm_one, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
  nlinarith [norm_nonneg (q1SymbolRitzLift c₁ c₂)]

/-- The same explicit correction, with the actual Schur inverse, has a
uniform dimensionless L2 operator bound. The grid scale is a separate bridge. -/
theorem q1_symbol_ritz_correction_norm (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤ (4 / 3 : ℝ) := by
  have hS := q1_symbol_schur_inverse_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  have hJ := q1_symbol_ritz_lift_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  calc
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤
        (‖q1SymbolRitzLift c₁ c₂‖ * ‖(q1SymbolSchur c₁ c₂)⁻¹‖) *
          ‖q1SymbolRitzLift c₁ c₂‖ := by
      unfold q1SymbolRitzCorrection
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((2 : ℝ) * (1 / 3)) * 2 :=
      mul_le_mul (mul_le_mul hJ hS (norm_nonneg _) (by norm_num)) hJ
        (norm_nonneg _) (by norm_num)
    _ = 4 / 3 := by norm_num

end QuantumAlgorithmResearch.RitzQuantumAccess

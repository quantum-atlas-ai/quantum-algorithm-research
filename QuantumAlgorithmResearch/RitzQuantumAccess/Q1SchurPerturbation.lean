import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurPerturbationData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzCorrection
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasGreen
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Parameter perturbation bridge and all-frequency executed physical-grid Ritz accuracy

This module proves the continuous-to-rounded parameter perturbation bounds for
`q1RitzLiftBlock`, `q1SchurBlock`, `(q1SchurBlock)⁻¹` (via the two-sided
coercivity inverse and exact resolvent identity), and `J * S⁻¹ * Jᴴ`. Consuming
the proved scalar error bounds for `t`, `r`, `s`, and the coarse weight ratios
together with the executed 4x4 integer pipeline `q1AngleAllRitzCorrectionScan`
and the zero-mode branch `q1IntegerZeroGreenScan`, it certifies the end-to-end
`L2Operator` accuracy of `q1AngleExecutedRitzBlock` on every frequency pair
`(j, l) : Fin N × Fin N`, the global block-diagonal operator
`q1AliasBlockExecutedCorrection`, and the physical-grid operator
`q1PeriodicExecutedRitz2D`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem abs_mul_sub_mul_le (x₁ x₂ y₁ y₂ M₁ M₂ e₁ e₂ : ℝ)
    (hx₁ : |x₁| ≤ M₁) (hy₂ : |y₂| ≤ M₂)
    (hx : |x₁ - x₂| ≤ e₁) (hy : |y₁ - y₂| ≤ e₂)
    (hM₁ : 0 ≤ M₁) (he₁ : 0 ≤ e₁) :
    |x₁ * y₁ - x₂ * y₂| ≤ M₁ * e₂ + M₂ * e₁ := by
  have hid : x₁ * y₁ - x₂ * y₂ = x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂ := by ring
  rw [hid]
  have h1 : |x₁ * (y₁ - y₂)| ≤ M₁ * e₂ := by
    rw [abs_mul]; exact mul_le_mul hx₁ hy (abs_nonneg _) hM₁
  have h2 : |(x₁ - x₂) * y₂| ≤ e₁ * M₂ := by
    rw [abs_mul]; exact mul_le_mul hx hy₂ (abs_nonneg _) he₁
  linarith [abs_add_le (x₁ * (y₁ - y₂)) ((x₁ - x₂) * y₂)]

private theorem q1_matrix_norm_le_general {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ v : n → ℂ,
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ K * ‖WithLp.toLp 2 v‖) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ K * ‖x‖
  exact hA (WithLp.ofLp x)

private theorem fin2x2_3_l2_norm_le_of_entry (A : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 4 * ε := by
  refine q1_matrix_norm_le_general A (4 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) (0, 0)‖ ^ 2 + ‖(A *ᵥ v) (0, 1)‖ ^ 2 +
        ‖(A *ᵥ v) (1, 0)‖ ^ 2 + ‖(A *ᵥ v) (1, 1)‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 2 × Fin 2))
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using h
  have hrow (i : Fin 2 × Fin 2) : ‖(A *ᵥ v) i‖ ≤ ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖) := by
    have heq : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    have h1 := norm_add_le (A i 0 * v 0 + A i 1 * v 1) (A i 2 * v 2)
    have h2 := norm_add_le (A i 0 * v 0) (A i 1 * v 1)
    rw [norm_mul] at h1
    rw [norm_mul, norm_mul] at h2
    have m0 := mul_le_mul_of_nonneg_right (hA i 0) (norm_nonneg (v 0))
    have m1 := mul_le_mul_of_nonneg_right (hA i 1) (norm_nonneg (v 1))
    have m2 := mul_le_mul_of_nonneg_right (hA i 2) (norm_nonneg (v 2))
    linarith
  have hrow_sq (i : Fin 2 × Fin 2) :
      ‖(A *ᵥ v) i‖ ^ 2 ≤ 4 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤ (ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖)) ^ 2 := by nlinarith
    have hcs : (‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2 ≤ 4 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 1‖ - ‖v 2‖),
        sq_nonneg (‖v 2‖ - ‖v 0‖), sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (4 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h00 := hrow_sq (0, 0)
    have h01 := hrow_sq (0, 1)
    have h10 := hrow_sq (1, 0)
    have h11 := hrow_sq (1, 1)
    nlinarith [hAv_sq, h00, h01, h10, h11]
  have hnonneg : 0 ≤ 4 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]

private theorem fin3_l2_norm_le_of_entry' (A : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ 3 * ε := by
  refine q1_matrix_norm_le_general A (3 * ε) (by linarith) fun v => ?_
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2 + ‖(A *ᵥ v) 2‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3))
    simpa [Fin.sum_univ_three, add_assoc] using h
  have hrow (i : Fin 3) : ‖(A *ᵥ v) i‖ ≤ ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖) := by
    have heq : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]
    have h1 := norm_add_le (A i 0 * v 0 + A i 1 * v 1) (A i 2 * v 2)
    have h2 := norm_add_le (A i 0 * v 0) (A i 1 * v 1)
    rw [norm_mul] at h1
    rw [norm_mul, norm_mul] at h2
    have m0 := mul_le_mul_of_nonneg_right (hA i 0) (norm_nonneg (v 0))
    have m1 := mul_le_mul_of_nonneg_right (hA i 1) (norm_nonneg (v 1))
    have m2 := mul_le_mul_of_nonneg_right (hA i 2) (norm_nonneg (v 2))
    linarith
  have hrow_sq (i : Fin 3) : ‖(A *ᵥ v) i‖ ^ 2 ≤ 3 * ε ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hr := hrow i
    have hpos : 0 ≤ ‖(A *ᵥ v) i‖ := norm_nonneg _
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤ (ε * (‖v 0‖ + ‖v 1‖ + ‖v 2‖)) ^ 2 := by nlinarith
    have hcs : (‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2 ≤ 3 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 1‖ - ‖v 2‖), sq_nonneg (‖v 2‖ - ‖v 0‖)]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hsum : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (3 * ε * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have h0 := hrow_sq 0
    have h1 := hrow_sq 1
    have h2 := hrow_sq 2
    nlinarith [hAv_sq, h0, h1, h2]
  have hnonneg : 0 ≤ 3 * ε * ‖WithLp.toLp 2 v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v)), hsum, hnonneg]

theorem q1_ritz_lift_perturbation (t₁ t₂ r₁ r₂ u₁ u₂ R₁ R₂ b ρ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hT : 0 < t₁ + t₂)
    (_hr₁ : |r₁| ≤ 2) (_hr₂ : |r₂| ≤ 2)
    (_hu₁ : 0 ≤ u₁) (_hu₂ : 0 ≤ u₂) (_hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let J' := q1RitzLiftBlock u₁ u₂ R₁ R₂
    (∀ i j, ‖J i j - J' i j‖ ≤ 2 * ρ + b) ∧
      ‖J - J'‖ ≤ 8 * ρ + 4 * b := by
  let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
  let J' := q1RitzLiftBlock u₁ u₂ R₁ R₂
  have hw₁_abs : |t₁ / (t₁ + t₂)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ht₁ hT.le)]
    exact (div_le_one hT).mpr (by linarith)
  have hw₂_abs : |t₂ / (t₁ + t₂)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ht₂ hT.le)]
    exact (div_le_one hT).mpr (by linarith)
  have hc₀ : |t₂ * r₂ / (t₁ + t₂) - u₂ * R₂ / (u₁ + u₂)| ≤ 2 * ρ + b := by
    have heq1 : t₂ * r₂ / (t₁ + t₂) = (t₂ / (t₁ + t₂)) * r₂ := by ring
    have heq2 : u₂ * R₂ / (u₁ + u₂) = (u₂ / (u₁ + u₂)) * R₂ := by ring
    rw [heq1, heq2]
    have h := abs_mul_sub_mul_le (t₂ / (t₁ + t₂)) (u₂ / (u₁ + u₂)) r₂ R₂ 1 2 ρ b
      hw₂_abs hR₂ herr_w₂ herr_r₂ (by norm_num) hρ
    linarith
  have hc₁ : |t₁ * r₁ / (t₁ + t₂) - u₁ * R₁ / (u₁ + u₂)| ≤ 2 * ρ + b := by
    have heq1 : t₁ * r₁ / (t₁ + t₂) = (t₁ / (t₁ + t₂)) * r₁ := by ring
    have heq2 : u₁ * R₁ / (u₁ + u₂) = (u₁ / (u₁ + u₂)) * R₁ := by ring
    rw [heq1, heq2]
    have h := abs_mul_sub_mul_le (t₁ / (t₁ + t₂)) (u₁ / (u₁ + u₂)) r₁ R₁ 1 2 ρ b
      hw₁_abs hR₁ herr_w₁ herr_r₁ (by norm_num) hρ
    linarith
  have hentry (i : Fin 2 × Fin 2) (j : Fin 3) : ‖J i j - J' i j‖ ≤ 2 * ρ + b := by
    by_cases hi : i = (0, 0)
    · subst hi
      fin_cases j
      · change ‖-(((t₂ * r₂ / (t₁ + t₂) : ℝ) : ℂ)) - -(((u₂ * R₂ / (u₁ + u₂) : ℝ) : ℂ))‖ ≤ 2 * ρ + b
        have hsub : -(((t₂ * r₂ / (t₁ + t₂) : ℝ) : ℂ)) - -(((u₂ * R₂ / (u₁ + u₂) : ℝ) : ℂ)) =
            (((-(t₂ * r₂ / (t₁ + t₂) - u₂ * R₂ / (u₁ + u₂)) : ℝ)) : ℂ) := by push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact hc₀
      · change ‖-(((t₁ * r₁ / (t₁ + t₂) : ℝ) : ℂ)) - -(((u₁ * R₁ / (u₁ + u₂) : ℝ) : ℂ))‖ ≤ 2 * ρ + b
        have hsub : -(((t₁ * r₁ / (t₁ + t₂) : ℝ) : ℂ)) - -(((u₁ * R₁ / (u₁ + u₂) : ℝ) : ℂ)) =
            (((-(t₁ * r₁ / (t₁ + t₂) - u₁ * R₁ / (u₁ + u₂)) : ℝ)) : ℂ) := by push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact hc₁
      · change ‖-(0 : ℂ) - -(0 : ℂ)‖ ≤ 2 * ρ + b
        simp; linarith
    · dsimp [J, J', q1RitzLiftBlock]
      rw [if_neg hi, if_neg hi, sub_self, norm_zero]
      linarith
  have hop : ‖J - J'‖ ≤ 8 * ρ + 4 * b := by
    have h4 := fin2x2_3_l2_norm_le_of_entry (J - J') (2 * ρ + b) (by linarith) hentry
    linarith
  exact ⟨hentry, hop⟩

private theorem q1_coercive_matrix_inverse' (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ z : Fin 3 → ℂ, 3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (S *ᵥ z)).re) :
    S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ ‖S⁻¹‖ ≤ (1 / 3 : ℝ) := by
  have hker (z : Fin 3 → ℂ) (hz : S *ᵥ z = 0) : z = 0 := by
    have hl := hS z
    rw [hz, dotProduct_zero, Complex.zero_re] at hl
    have hn : 0 ≤ ∑ i, Complex.normSq (z i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)
    have hs : ∑ i, Complex.normSq (z i) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => Complex.normSq_nonneg (z i))).mp hs
    funext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  have hinj : Function.Injective S.mulVec := by
    intro x y hxy
    have hz : S *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hz)
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have hright := Matrix.mul_nonsing_inv S hd
  have hleft := Matrix.nonsing_inv_mul S hd
  refine ⟨hright, hleft, ?_⟩
  refine Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le (by norm_num) S⁻¹ fun v => ?_
  let z : Fin 3 → ℂ := S⁻¹ *ᵥ v
  have hSz : S *ᵥ z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i, Complex.normSq (z i) := by
    simpa only [Complex.normSq_eq_norm_sq] using
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 3))
  have hl := hS z
  rw [hSz, ← hsq] at hl
  have hcs : (dotProduct (star z) v).re ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ)
      (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
    exact h
  have hm : ‖WithLp.toLp 2 z‖ * (3 * ‖WithLp.toLp 2 z‖) ≤
      ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by nlinarith [hl.trans hcs]
  change ‖WithLp.toLp 2 z‖ ≤ (1 / 3 : ℝ) * ‖WithLp.toLp 2 v‖
  by_cases hz : ‖WithLp.toLp 2 z‖ = 0
  · rw [hz]; positivity
  · have hp : 0 < ‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hb := (mul_le_mul_iff_right₀ hp).mp hm
    linarith

theorem q1_schur_block_and_inverse_perturbation
    (t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 3) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 3) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) (hs₁ : 3 ≤ s₁) (hs₂ : 3 ≤ s₂)
    (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 3) (hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 3) (hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2) (hS₁ : 3 ≤ S₁) (hS₂ : 3 ≤ S₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (herr_t₁ : |t₁ - u₁| ≤ a) (herr_t₂ : |t₂ - u₂| ≤ a)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_s₁ : |s₁ - S₁| ≤ c) (herr_s₂ : |s₂ - S₂| ≤ c)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let S' := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
    let E := 9 * a + 24 * b + 2 * c + 12 * ρ
    (∀ i j, ‖S i j - S' i j‖ ≤ E) ∧
      ‖S - S'‖ ≤ 3 * E ∧
      ‖S⁻¹ - S'⁻¹‖ ≤ (1 / 3 : ℝ) * E := by
  let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
  let S' := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
  let E := 9 * a + 24 * b + 2 * c + 12 * ρ
  have ht₁_abs : |t₁| ≤ 3 := by rw [abs_of_nonneg ht₁.1]; exact ht₁.2
  have ht₂_abs : |t₂| ≤ 3 := by rw [abs_of_nonneg ht₂.1]; exact ht₂.2
  have hu₁_abs : |u₁| ≤ 3 := by rw [abs_of_nonneg hu₁.1]; exact hu₁.2
  have hu₂_abs : |u₂| ≤ 3 := by rw [abs_of_nonneg hu₂.1]; exact hu₂.2
  have hr₁_sq_abs : |r₁ ^ 2| ≤ 4 := by
    rw [abs_pow]; obtain ⟨hlo, hhi⟩ := abs_le.mp hr₁; nlinarith [abs_nonneg r₁]
  have hr₂_sq_abs : |r₂ ^ 2| ≤ 4 := by
    rw [abs_pow]; obtain ⟨hlo, hhi⟩ := abs_le.mp hr₂; nlinarith [abs_nonneg r₂]
  have hR₁_sq_abs : |R₁ ^ 2| ≤ 4 := by
    rw [abs_pow]; obtain ⟨hlo, hhi⟩ := abs_le.mp hR₁; nlinarith [abs_nonneg R₁]
  have hR₂_sq_abs : |R₂ ^ 2| ≤ 4 := by
    rw [abs_pow]; obtain ⟨hlo, hhi⟩ := abs_le.mp hR₂; nlinarith [abs_nonneg R₂]
  have hw₁'_abs : |u₁ / (u₁ + u₂)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hu₁.1 hU.le)]
    exact (div_le_one hU).mpr (by linarith)
  have hw₂'_abs : |u₂ / (u₁ + u₂)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hu₂.1 hU.le)]
    exact (div_le_one hU).mpr (by linarith)
  have herr_r₁_sq : |r₁ ^ 2 - R₁ ^ 2| ≤ 4 * b := by
    rw [pow_two, pow_two]
    have h := abs_mul_sub_mul_le r₁ R₁ r₁ R₁ 2 2 b b hr₁ hR₁ herr_r₁ herr_r₁ (by norm_num) hb
    linarith
  have herr_r₂_sq : |r₂ ^ 2 - R₂ ^ 2| ≤ 4 * b := by
    rw [pow_two, pow_two]
    have h := abs_mul_sub_mul_le r₂ R₂ r₂ R₂ 2 2 b b hr₂ hR₂ herr_r₂ herr_r₂ (by norm_num) hb
    linarith
  have herr_b₁ : |t₁ * r₁ - u₁ * R₁| ≤ 2 * a + 3 * b := by
    have h := abs_mul_sub_mul_le t₁ u₁ r₁ R₁ 3 2 a b ht₁_abs hR₁ herr_t₁ herr_r₁ (by norm_num) ha
    linarith
  have herr_b₂ : |t₂ * r₂ - u₂ * R₂| ≤ 2 * a + 3 * b := by
    have h := abs_mul_sub_mul_le t₂ u₂ r₂ R₂ 3 2 a b ht₂_abs hR₂ herr_t₂ herr_r₂ (by norm_num) ha
    linarith
  have herr_tr₁ : |t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2| ≤ 4 * a + 12 * b := by
    have h := abs_mul_sub_mul_le t₁ u₁ (r₁ ^ 2) (R₁ ^ 2) 3 4 a (4 * b)
      ht₁_abs hR₁_sq_abs herr_t₁ herr_r₁_sq (by norm_num) ha
    linarith
  have herr_tr₂ : |t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2| ≤ 4 * a + 12 * b := by
    have h := abs_mul_sub_mul_le t₂ u₂ (r₂ ^ 2) (R₂ ^ 2) 3 4 a (4 * b)
      ht₂_abs hR₂_sq_abs herr_t₂ herr_r₂_sq (by norm_num) ha
    linarith
  have htr₁_abs : |t₁ * r₁ ^ 2| ≤ 12 := by
    rw [abs_mul]; have h := mul_le_mul ht₁_abs hr₁_sq_abs (abs_nonneg _) (by norm_num); linarith
  have htr₂_abs : |t₂ * r₂ ^ 2| ≤ 12 := by
    rw [abs_mul]; have h := mul_le_mul ht₂_abs hr₂_sq_abs (abs_nonneg _) (by norm_num); linarith
  have herr_elim₁ : |(t₁ * r₁) ^ 2 / (t₁ + t₂) - (u₁ * R₁) ^ 2 / (u₁ + u₂)| ≤
      4 * a + 12 * b + 12 * ρ := by
    have heq1 : (t₁ * r₁) ^ 2 / (t₁ + t₂) = (t₁ * r₁ ^ 2) * (t₁ / (t₁ + t₂)) := by ring
    have heq2 : (u₁ * R₁) ^ 2 / (u₁ + u₂) = (u₁ * R₁ ^ 2) * (u₁ / (u₁ + u₂)) := by ring
    rw [heq1, heq2]
    have h := abs_mul_sub_mul_le (t₁ * r₁ ^ 2) (u₁ * R₁ ^ 2) (t₁ / (t₁ + t₂)) (u₁ / (u₁ + u₂))
      12 1 (4 * a + 12 * b) ρ htr₁_abs hw₁'_abs herr_tr₁ herr_w₁ (by norm_num) (by linarith)
    linarith
  have herr_elim₂ : |(t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂)| ≤
      4 * a + 12 * b + 12 * ρ := by
    have heq1 : (t₂ * r₂) ^ 2 / (t₁ + t₂) = (t₂ * r₂ ^ 2) * (t₂ / (t₁ + t₂)) := by ring
    have heq2 : (u₂ * R₂) ^ 2 / (u₁ + u₂) = (u₂ * R₂ ^ 2) * (u₂ / (u₁ + u₂)) := by ring
    rw [heq1, heq2]
    have h := abs_mul_sub_mul_le (t₂ * r₂ ^ 2) (u₂ * R₂ ^ 2) (t₂ / (t₁ + t₂)) (u₂ / (u₁ + u₂))
      12 1 (4 * a + 12 * b) ρ htr₂_abs hw₂'_abs herr_tr₂ herr_w₂ (by norm_num) (by linarith)
    linarith
  have hb₁_abs : |t₁ * r₁| ≤ 6 := by
    rw [abs_mul]; have h := mul_le_mul ht₁_abs hr₁ (abs_nonneg _) (by norm_num); linarith
  have herr_tr₁r₂ : |(t₁ * r₁) * r₂ - (u₁ * R₁) * R₂| ≤ 4 * a + 12 * b := by
    have h := abs_mul_sub_mul_le (t₁ * r₁) (u₁ * R₁) r₂ R₂ 6 2 (2 * a + 3 * b) b
      hb₁_abs hR₂ herr_b₁ herr_r₂ (by norm_num) (by linarith)
    linarith
  have htr₁r₂_abs : |(t₁ * r₁) * r₂| ≤ 12 := by
    rw [abs_mul]; have h := mul_le_mul hb₁_abs hr₂ (abs_nonneg _) (by norm_num); linarith
  have herr_off : |-(t₂ * r₂) * (t₁ * r₁) / (t₁ + t₂) - -(u₂ * R₂) * (u₁ * R₁) / (u₁ + u₂)| ≤
      4 * a + 12 * b + 12 * ρ := by
    have heq : -(t₂ * r₂) * (t₁ * r₁) / (t₁ + t₂) - -(u₂ * R₂) * (u₁ * R₁) / (u₁ + u₂) =
        -(((t₁ * r₁) * r₂) * (t₂ / (t₁ + t₂)) - ((u₁ * R₁) * R₂) * (u₂ / (u₁ + u₂))) := by ring
    rw [heq, abs_neg]
    have h := abs_mul_sub_mul_le ((t₁ * r₁) * r₂) ((u₁ * R₁) * R₂) (t₂ / (t₁ + t₂)) (u₂ / (u₁ + u₂))
      12 1 (4 * a + 12 * b) ρ htr₁r₂_abs hw₂'_abs herr_tr₁r₂ herr_w₂ (by norm_num) (by linarith)
    linarith
  have hentry00 : ‖((t₁ + (s₂ + t₂ * r₂ ^ 2) - (t₂ * r₂) ^ 2 / (t₁ + t₂) : ℝ) : ℂ) -
      ((u₁ + (S₂ + u₂ * R₂ ^ 2) - (u₂ * R₂) ^ 2 / (u₁ + u₂) : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hid : (t₁ + (s₂ + t₂ * r₂ ^ 2) - (t₂ * r₂) ^ 2 / (t₁ + t₂)) -
        (u₁ + (S₂ + u₂ * R₂ ^ 2) - (u₂ * R₂) ^ 2 / (u₁ + u₂)) =
        ((t₁ - u₁) + (s₂ - S₂)) + ((t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2) -
          ((t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂))) := by ring
    rw [hid]
    have h1 := abs_add_le ((t₁ - u₁) + (s₂ - S₂))
      ((t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2) - ((t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂)))
    have h2 := abs_add_le (t₁ - u₁) (s₂ - S₂)
    have h3 := abs_sub_le (t₂ * r₂ ^ 2) (u₂ * R₂ ^ 2 + ((t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂))) (u₂ * R₂ ^ 2)
    have h3' : |(t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2) - ((t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂))| ≤
        |t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2| + |(t₂ * r₂) ^ 2 / (t₁ + t₂) - (u₂ * R₂) ^ 2 / (u₁ + u₂)| := by
      exact abs_sub _ _
    dsimp [E]; linarith only [h1, h2, h3', herr_t₁, herr_s₂, herr_tr₂, herr_elim₂, ha, hb, hc, hρ]
  have hentry11 : ‖((s₁ + t₁ * r₁ ^ 2 + t₂ - (t₁ * r₁) ^ 2 / (t₁ + t₂) : ℝ) : ℂ) -
      ((S₁ + u₁ * R₁ ^ 2 + u₂ - (u₁ * R₁) ^ 2 / (u₁ + u₂) : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hid : (s₁ + t₁ * r₁ ^ 2 + t₂ - (t₁ * r₁) ^ 2 / (t₁ + t₂)) -
        (S₁ + u₁ * R₁ ^ 2 + u₂ - (u₁ * R₁) ^ 2 / (u₁ + u₂)) =
        ((t₂ - u₂) + (s₁ - S₁)) + ((t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) -
          ((t₁ * r₁) ^ 2 / (t₁ + t₂) - (u₁ * R₁) ^ 2 / (u₁ + u₂))) := by ring
    rw [hid]
    have h1 := abs_add_le ((t₂ - u₂) + (s₁ - S₁))
      ((t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) - ((t₁ * r₁) ^ 2 / (t₁ + t₂) - (u₁ * R₁) ^ 2 / (u₁ + u₂)))
    have h2 := abs_add_le (t₂ - u₂) (s₁ - S₁)
    have h3' : |(t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) - ((t₁ * r₁) ^ 2 / (t₁ + t₂) - (u₁ * R₁) ^ 2 / (u₁ + u₂))| ≤
        |t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2| + |(t₁ * r₁) ^ 2 / (t₁ + t₂) - (u₁ * R₁) ^ 2 / (u₁ + u₂)| := by
      exact abs_sub _ _
    dsimp [E]; linarith only [h1, h2, h3', herr_t₂, herr_s₁, herr_tr₁, herr_elim₁, ha, hb, hc, hρ]
  have hentry22 : ‖((s₁ + t₁ * r₁ ^ 2 + (s₂ + t₂ * r₂ ^ 2) : ℝ) : ℂ) -
      ((S₁ + u₁ * R₁ ^ 2 + (S₂ + u₂ * R₂ ^ 2) : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hid : (s₁ + t₁ * r₁ ^ 2 + (s₂ + t₂ * r₂ ^ 2)) -
        (S₁ + u₁ * R₁ ^ 2 + (S₂ + u₂ * R₂ ^ 2)) =
        ((s₁ - S₁) + (s₂ - S₂)) + ((t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) + (t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2)) := by ring
    rw [hid]
    have h1 := abs_add_le ((s₁ - S₁) + (s₂ - S₂))
      ((t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) + (t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2))
    have h2 := abs_add_le (s₁ - S₁) (s₂ - S₂)
    have h3 := abs_add_le (t₁ * r₁ ^ 2 - u₁ * R₁ ^ 2) (t₂ * r₂ ^ 2 - u₂ * R₂ ^ 2)
    dsimp [E]; linarith only [h1, h2, h3, herr_s₁, herr_s₂, herr_tr₁, herr_tr₂, ha, hb, hc, hρ]
  have hentry01 : ‖((-(t₂ * r₂) * (t₁ * r₁) / (t₁ + t₂) : ℝ) : ℂ) -
      ((-(u₂ * R₂) * (u₁ * R₁) / (u₁ + u₂) : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [E]; linarith only [herr_off, ha, hb, hc, hρ]
  have hentry10 : ‖((-(t₁ * r₁) * (t₂ * r₂) / (t₁ + t₂) : ℝ) : ℂ) -
      ((-(u₁ * R₁) * (u₂ * R₂) / (u₁ + u₂) : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hid : -(t₁ * r₁) * (t₂ * r₂) / (t₁ + t₂) - -(u₁ * R₁) * (u₂ * R₂) / (u₁ + u₂) =
        -(t₂ * r₂) * (t₁ * r₁) / (t₁ + t₂) - -(u₂ * R₂) * (u₁ * R₁) / (u₁ + u₂) := by ring
    rw [hid]; dsimp [E]; linarith only [herr_off, ha, hb, hc, hρ]
  have hentry02 : ‖((t₁ * r₁ : ℝ) : ℂ) - ((u₁ * R₁ : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [E]; linarith only [herr_b₁, ha, hb, hc, hρ]
  have hentry12 : ‖((t₂ * r₂ : ℝ) : ℂ) - ((u₂ * R₂ : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [E]; linarith only [herr_b₂, ha, hb, hc, hρ]
  have hentry (i j : Fin 3) : ‖S i j - S' i j‖ ≤ E := by
    fin_cases i <;> fin_cases j
    · exact hentry00
    · exact hentry01
    · exact hentry02
    · exact hentry10
    · exact hentry11
    · exact hentry12
    · exact hentry02
    · exact hentry12
    · exact hentry22
  have hS_diff : ‖S - S'‖ ≤ 3 * E :=
    fin3_l2_norm_le_of_entry' (S - S') E (by dsimp [E]; linarith) hentry
  obtain ⟨_, hS_left, hS_norm⟩ :=
    q1_coercive_matrix_inverse' S (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower t₁ t₂ r₁ r₂ s₁ s₂ ht₁.1 ht₂.1 hT hs₁ hs₂)
  obtain ⟨hS'_right, _, hS'_norm⟩ :=
    q1_coercive_matrix_inverse' S' (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower u₁ u₂ R₁ R₂ S₁ S₂ hu₁.1 hu₂.1 hU hS₁ hS₂)
  have hres : S⁻¹ - S'⁻¹ = S⁻¹ * (S' - S) * S'⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc S⁻¹ S' S'⁻¹, hS'_right,
      Matrix.mul_one, hS_left, Matrix.one_mul]
  have hinv_diff : ‖S⁻¹ - S'⁻¹‖ ≤ (1 / 3 : ℝ) * E := by
    rw [hres]
    have hm1 : ‖S⁻¹ * (S' - S) * S'⁻¹‖ ≤ ‖S⁻¹ * (S' - S)‖ * ‖S'⁻¹‖ := Matrix.l2_opNorm_mul _ _
    have hm2 : ‖S⁻¹ * (S' - S)‖ ≤ ‖S⁻¹‖ * ‖S' - S‖ := Matrix.l2_opNorm_mul _ _
    have hneg : ‖S' - S‖ = ‖S - S'‖ := norm_sub_rev S' S
    rw [hneg] at hm2
    have hm3 : ‖S⁻¹ * (S' - S)‖ ≤ (1 / 3 : ℝ) * (3 * E) :=
      hm2.trans (mul_le_mul hS_norm hS_diff (norm_nonneg _) (by norm_num))
    have hm4 : ‖S⁻¹ * (S' - S) * S'⁻¹‖ ≤ ((1 / 3 : ℝ) * (3 * E)) * (1 / 3 : ℝ) :=
      hm1.trans (mul_le_mul hm3 hS'_norm (norm_nonneg _) (by dsimp [E]; linarith))
    linarith
  exact ⟨hentry, hS_diff, hinv_diff⟩

theorem q1_ritz_correction_parameter_perturbation
    (t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 3) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 3) (hT : 0 < t₁ + t₂)
    (hr₁ : |r₁| ≤ 2) (hr₂ : |r₂| ≤ 2) (hs₁ : 3 ≤ s₁) (hs₂ : 3 ≤ s₂)
    (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 3) (hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 3) (hU : 0 < u₁ + u₂)
    (hR₁ : |R₁| ≤ 2) (hR₂ : |R₂| ≤ 2) (hS₁ : 3 ≤ S₁) (hS₂ : 3 ≤ S₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (herr_t₁ : |t₁ - u₁| ≤ a) (herr_t₂ : |t₂ - u₂| ≤ a)
    (herr_r₁ : |r₁ - R₁| ≤ b) (herr_r₂ : |r₂ - R₂| ≤ b)
    (herr_s₁ : |s₁ - S₁| ≤ c) (herr_s₂ : |s₂ - S₂| ≤ c)
    (herr_w₁ : |t₁ / (t₁ + t₂) - u₁ / (u₁ + u₂)| ≤ ρ)
    (herr_w₂ : |t₂ / (t₁ + t₂) - u₂ / (u₁ + u₂)| ≤ ρ) :
    let J := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let J' := q1RitzLiftBlock u₁ u₂ R₁ R₂
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let S' := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
    let E := 9 * a + 24 * b + 2 * c + 12 * ρ
    ‖J * S⁻¹ * Jᴴ - J' * S'⁻¹ * J'ᴴ‖ ≤ 2 * (8 * ρ + 4 * b) + 3 * E := by
  intro J J' S S' E
  obtain ⟨_, hJ_diff⟩ := q1_ritz_lift_perturbation t₁ t₂ r₁ r₂ u₁ u₂ R₁ R₂ b ρ
    ht₁.1 ht₂.1 hT hr₁ hr₂ hu₁.1 hu₂.1 hU hR₁ hR₂ hb hρ herr_r₁ herr_r₂ herr_w₁ herr_w₂
  obtain ⟨_, _, hS_inv_diff⟩ := q1_schur_block_and_inverse_perturbation
    t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b c ρ
    ht₁ ht₂ hT hr₁ hr₂ hs₁ hs₂ hu₁ hu₂ hU hR₁ hR₂ hS₁ hS₂
    ha hb hc hρ herr_t₁ herr_t₂ herr_r₁ herr_r₂ herr_s₁ herr_s₂ herr_w₁ herr_w₂
  obtain ⟨hJ_sq, _⟩ := q1_ritz_lift_block_norm_and_perturbation t₁ t₂ r₁ r₂ S⁻¹ S⁻¹
    ht₁.1 ht₂.1 hT hr₁ hr₂
  obtain ⟨hJ'_sq, _⟩ := q1_ritz_lift_block_norm_and_perturbation u₁ u₂ R₁ R₂ S'⁻¹ S'⁻¹
    hu₁.1 hu₂.1 hU hR₁ hR₂
  have hJ_le3 : ‖J‖ ≤ 3 := by nlinarith [norm_nonneg J, hJ_sq]
  have hJ'_le3 : ‖J'‖ ≤ 3 := by nlinarith [norm_nonneg J', hJ'_sq]
  obtain ⟨_, _, hS_inv_norm⟩ :=
    q1_coercive_matrix_inverse' S (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower t₁ t₂ r₁ r₂ s₁ s₂ ht₁.1 ht₂.1 hT hs₁ hs₂)
  obtain ⟨_, _, hS'_inv_norm⟩ :=
    q1_coercive_matrix_inverse' S' (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower u₁ u₂ R₁ R₂ S₁ S₂ hu₁.1 hu₂.1 hU hS₁ hS₂)
  have htele : J * S⁻¹ * Jᴴ - J' * S'⁻¹ * J'ᴴ =
      (J - J') * S⁻¹ * Jᴴ + J' * (S⁻¹ - S'⁻¹) * Jᴴ + J' * S'⁻¹ * (J - J')ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
    abel
  have hterm1 : ‖(J - J') * S⁻¹ * Jᴴ‖ ≤ 8 * ρ + 4 * b := by
    have hm1 := Matrix.l2_opNorm_mul ((J - J') * S⁻¹) Jᴴ
    have hm2 := Matrix.l2_opNorm_mul (J - J') S⁻¹
    rw [Matrix.l2_opNorm_conjTranspose] at hm1
    have hm3 : ‖(J - J') * S⁻¹‖ ≤ (8 * ρ + 4 * b) * (1 / 3 : ℝ) :=
      hm2.trans (mul_le_mul hJ_diff hS_inv_norm (norm_nonneg _) (by linarith))
    have hm4 : ‖(J - J') * S⁻¹ * Jᴴ‖ ≤ ((8 * ρ + 4 * b) * (1 / 3 : ℝ)) * 3 :=
      hm1.trans (mul_le_mul hm3 hJ_le3 (norm_nonneg _) (by linarith))
    linarith
  have hterm2 : ‖J' * (S⁻¹ - S'⁻¹) * Jᴴ‖ ≤ 3 * E := by
    have hm1 := Matrix.l2_opNorm_mul (J' * (S⁻¹ - S'⁻¹)) Jᴴ
    have hm2 := Matrix.l2_opNorm_mul J' (S⁻¹ - S'⁻¹)
    rw [Matrix.l2_opNorm_conjTranspose] at hm1
    have hm3 : ‖J' * (S⁻¹ - S'⁻¹)‖ ≤ 3 * ((1 / 3 : ℝ) * E) :=
      hm2.trans (mul_le_mul hJ'_le3 hS_inv_diff (norm_nonneg _) (by norm_num))
    have hm4 : ‖J' * (S⁻¹ - S'⁻¹) * Jᴴ‖ ≤ (3 * ((1 / 3 : ℝ) * E)) * 3 :=
      hm1.trans (mul_le_mul hm3 hJ_le3 (norm_nonneg _) (by dsimp [E]; linarith))
    linarith
  have hterm3 : ‖J' * S'⁻¹ * (J - J')ᴴ‖ ≤ 8 * ρ + 4 * b := by
    have hm1 := Matrix.l2_opNorm_mul (J' * S'⁻¹) (J - J')ᴴ
    have hm2 := Matrix.l2_opNorm_mul J' S'⁻¹
    rw [Matrix.l2_opNorm_conjTranspose] at hm1
    have hm3 : ‖J' * S'⁻¹‖ ≤ 3 * (1 / 3 : ℝ) :=
      hm2.trans (mul_le_mul hJ'_le3 hS'_inv_norm (norm_nonneg _) (by norm_num))
    have hm4 : ‖J' * S'⁻¹ * (J - J')ᴴ‖ ≤ (3 * (1 / 3 : ℝ)) * (8 * ρ + 4 * b) :=
      hm1.trans (mul_le_mul hm3 hJ_diff (norm_nonneg _) (by norm_num))
    linarith
  rw [htele]
  have htri1 := norm_add_le ((J - J') * S⁻¹ * Jᴴ + J' * (S⁻¹ - S'⁻¹) * Jᴴ) (J' * S'⁻¹ * (J - J')ᴴ)
  have htri2 := norm_add_le ((J - J') * S⁻¹ * Jᴴ) (J' * (S⁻¹ - S'⁻¹) * Jᴴ)
  linarith

private theorem true_symbol_param_bounds (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) :
    let t := 3 * (1 - c ^ 2) / (1 + 2 * c ^ 2)
    let r := 3 * c / Real.sqrt (4 - c ^ 2)
    let s := 12 * (1 + 2 * c ^ 2) / (4 - c ^ 2)
    (0 ≤ t ∧ t ≤ 3) ∧ |r| ≤ 2 ∧ 3 ≤ s := by
  have hcert := q1_alias_coupling_bound_signed c 0 hc.1 hc.2
    (by norm_num) (by norm_num) (Or.inr (by norm_num))
  dsimp only at hcert
  have hrabs : |3 * c / Real.sqrt (4 - c ^ 2)| ≤ 2 := by
    have hsq := hcert.1.2.2.1
    have hab := sq_abs (3 * c / Real.sqrt (4 - c ^ 2))
    have hn := abs_nonneg (3 * c / Real.sqrt (4 - c ^ 2))
    nlinarith only [hsq, hab, hn]
  exact ⟨⟨hcert.1.1, hcert.1.2.1⟩, hrabs, hcert.1.2.2.2.1⟩

private theorem pow2_q_ge_512_pow2_B (N : ℕ) [NeZero N] (B : ℕ) :
    512 * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (2 * N.size + B + 7) := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_size : 1 ≤ N.size := Nat.succ_le_of_lt (Nat.size_pos.mpr hN_pos)
  have hle : B + 9 ≤ 2 * N.size + B + 7 := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
  have h9 : (2 : ℝ) ^ (B + 9) = 512 * (2 : ℝ) ^ B := by rw [pow_add]; norm_num; ring
  linarith

private theorem q1_symbol_ritz_correction_eq_blocks (c₁ c₂ : ℝ) :
    let t₁ := 3 * (1 - c₁ ^ 2) / (1 + 2 * c₁ ^ 2)
    let t₂ := 3 * (1 - c₂ ^ 2) / (1 + 2 * c₂ ^ 2)
    let r₁ := 3 * c₁ / Real.sqrt (4 - c₁ ^ 2)
    let r₂ := 3 * c₂ / Real.sqrt (4 - c₂ ^ 2)
    let s₁ := 12 * (1 + 2 * c₁ ^ 2) / (4 - c₁ ^ 2)
    let s₂ := 12 * (1 + 2 * c₂ ^ 2) / (4 - c₂ ^ 2)
    q1SymbolRitzCorrection c₁ c₂ =
      q1RitzLiftBlock t₁ t₂ r₁ r₂ * (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂)⁻¹ *
        (q1RitzLiftBlock t₁ t₂ r₁ r₂)ᴴ := rfl

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1AnglePipelineInverseScan q1AngleRitzLiftScan q1AngleRitzCorrectionScan
  q1IntegerZeroGreenScan Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock q1RitzLiftBlock q1SymbolRitzCorrection

theorem q1_angle_executed_ritz_block_error (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    let q := 2 * N.size + B + 7
    let C := q1AngleAllRitzCorrectionScan N j l B d b
    let D_out := q1AngleExecutedRitzBlock N j l B d b
    let D_true := q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)
    0 < C.denominator ∧
      (∀ i k, -(18 * (2 : ℤ) ^ b) ≤ C.entries i k ∧ C.entries i k ≤ 18 * (2 : ℤ) ^ b) ∧
      (∀ i k, (C.entries i k).natAbs.size ≤ b + 6) ∧
      ‖D_out - D_true‖ ≤ 16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
      C.charge ≤ 268435456 * (q + d + b + 8) ^ 3 := by
  let q := 2 * N.size + B + 7
  by_cases hzero : (j, l) = (0, 0)
  · have hj0 : j = 0 := (Prod.mk.injEq j l 0 0).mp hzero |>.1
    have hl0 : l = 0 := (Prod.mk.injEq j l 0 0).mp hzero |>.2
    have hcoarse0 : q1SymbolCoarseValue (q1AliasCos N j) (q1AliasCos N l) = 0 :=
      (q1_symbol_coarse_zero_iff (q1AliasCos N j) (q1AliasCos N l)
        (q1_alias_cos_bounds N j).1 (q1_alias_cos_bounds N j).2
        (q1_alias_cos_bounds N l).1 (q1_alias_cos_bounds N l).2).mpr
        ⟨(q1_alias_cos_sq_eq_one_iff N j).mpr hj0, (q1_alias_cos_sq_eq_one_iff N l).mpr hl0⟩
    have hD_true_zero : q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l) =
        q1SymbolZeroGreen :=
      q1_symbol_zero_correction (q1AliasCos N j) (q1AliasCos N l)
        (q1_alias_cos_bounds N j).1 (q1_alias_cos_bounds N j).2
        (q1_alias_cos_bounds N l).1 (q1_alias_cos_bounds N l).2 hcoarse0
    obtain ⟨hZ_den, hZ_bnd, hZ_words, _, hZ_op, hZ_fee⟩ := q1_integer_zero_green_scan b
    dsimp only [q1AngleAllRitzCorrectionScan, q1AngleExecutedRitzBlock]
    rw [if_pos hzero, hD_true_zero]
    refine ⟨hZ_den, ?_, ?_, ?_, ?_⟩
    · intro i k
      obtain ⟨hlo, hhi⟩ := hZ_bnd i k
      have hB_pos : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      exact ⟨by linarith, by linarith⟩
    · intro i k
      have hw := hZ_words i k
      omega
    · have hB_nonneg : (0 : ℝ) ≤ 16 / (2 : ℝ) ^ B := by positivity
      have hd_nonneg : (0 : ℝ) ≤ 15 / (2 : ℝ) ^ d := by positivity
      linarith
    · let M_scale := q + d + b + 8
      have hM1 : 1 ≤ M_scale := by dsimp [M_scale]; omega
      have hM_23 : M_scale ^ 2 ≤ M_scale ^ 3 := pow_le_pow_right₀ hM1 (by decide : 2 ≤ 3)
      have hstep : b + 8 ≤ M_scale := by dsimp [M_scale]; omega
      have h1 := hZ_fee.trans (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hstep 2))
      have h2 := h1.trans (Nat.mul_le_mul_left 65536 hM_23)
      dsimp only [M_scale, q] at h2
      omega
  · obtain ⟨hC_den, hC_bnd, hC_words, _, _, hC_comb, _, hC_fee⟩ :=
      q1_angle_ritz_correction_scan N j l hzero B d b
    dsimp only [q1AngleAllRitzCorrectionScan, q1AngleExecutedRitzBlock]
    rw [if_neg hzero]
    refine ⟨hC_den, hC_bnd, hC_words, ?_, hC_fee⟩
    let Q := (2 : ℝ) ^ q
    let c₁ := q1AliasCos N j
    let c₂ := q1AliasCos N l
    let t₁ := 3 * (1 - c₁ ^ 2) / (1 + 2 * c₁ ^ 2)
    let t₂ := 3 * (1 - c₂ ^ 2) / (1 + 2 * c₂ ^ 2)
    let r₁ := 3 * c₁ / Real.sqrt (4 - c₁ ^ 2)
    let r₂ := 3 * c₂ / Real.sqrt (4 - c₂ ^ 2)
    let s₁ := 12 * (1 + 2 * c₁ ^ 2) / (4 - c₁ ^ 2)
    let s₂ := 12 * (1 + 2 * c₂ ^ 2) / (4 - c₂ ^ 2)
    let u₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let u₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let R₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let R₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let S₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let S₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    have hc₁_b := true_symbol_param_bounds c₁ (q1_alias_cos_bounds N j)
    have hc₂_b := true_symbol_param_bounds c₂ (q1_alias_cos_bounds N l)
    have hgap_true := q1_frequency_coarse_gap N j l hzero
    have h2N : (0 : ℝ) < (2 * N : ℕ) := by
      exact_mod_cast Nat.mul_pos (by decide) (NeZero.pos N)
    have hT : 0 < t₁ + t₂ := by
      have hpos : (0 : ℝ) < 16 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by positivity
      exact hpos.trans_le hgap_true
    have hu₁_b := q1_angle_t_bounds N j q q q q
    have hu₂_b := q1_angle_t_bounds N l q q q q
    have hR₁_b := abs_le.mpr (q1_angle_r_bounds N j q q q q q)
    have hR₂_b := abs_le.mpr (q1_angle_r_bounds N l q q q q q)
    have hS₁_b := (q1_angle_s_bounds N j q q q q).1
    have hS₂_b := (q1_angle_s_bounds N l q q q q).1
    obtain ⟨hU_gap, herr_w₁, herr_w₂⟩ := q1_angle_coarse_ratio_precision N j l hzero B
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hU : 0 < u₁ + u₂ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / (N : ℝ) ^ 2) hU_gap
    have hQ_pos : (0 : ℝ) < Q := by dsimp [Q]; positivity
    have hqp2 : (2 : ℝ) ^ (q + 2) = 4 * Q := by dsimp [Q]; rw [pow_add]; norm_num; ring
    have herr_t₁ : |t₁ - u₁| ≤ (125 / 8 : ℝ) / Q := by
      have h := q1_angle_t_error N j q q q q
      rw [abs_sub_comm] at h
      have hrhs : (9 / 2 : ℝ) * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 1 / Q = (125 / 8 : ℝ) / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    have herr_t₂ : |t₂ - u₂| ≤ (125 / 8 : ℝ) / Q := by
      have h := q1_angle_t_error N l q q q q
      rw [abs_sub_comm] at h
      have hrhs : (9 / 2 : ℝ) * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 1 / Q = (125 / 8 : ℝ) / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    have herr_r₁ : |r₁ - R₁| ≤ (35 / 3 : ℝ) / Q := by
      have h := q1_angle_r_error N j q q q q q
      rw [abs_sub_comm] at h
      have hrhs : (8 / 3 : ℝ) * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 2 / Q + 1 / Q = (35 / 3 : ℝ) / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    have herr_r₂ : |r₂ - R₂| ≤ (35 / 3 : ℝ) / Q := by
      have h := q1_angle_r_error N l q q q q q
      rw [abs_sub_comm] at h
      have hrhs : (8 / 3 : ℝ) * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 2 / Q + 1 / Q = (35 / 3 : ℝ) / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    have herr_s₁ : |s₁ - S₁| ≤ 79 / Q := by
      have h := q1_angle_s_error N j q q q q
      rw [abs_sub_comm] at h
      have hrhs : 24 * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 1 / Q = 79 / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    have herr_s₂ : |s₂ - S₂| ≤ 79 / Q := by
      have h := q1_angle_s_error N l q q q q
      rw [abs_sub_comm] at h
      have hrhs : 24 * (2 / Q + 1 / Q + 1 / (2 : ℝ) ^ (q + 2)) + 1 / Q = 79 / Q := by
        rw [hqp2]; field_simp [hQ_pos.ne']; ring
      linarith
    let a := (125 / 8 : ℝ) / Q
    let b_err := (35 / 3 : ℝ) / Q
    let c_err := 79 / Q
    let ρ := 3 / (32 * (2 : ℝ) ^ B)
    have hpert := q1_ritz_correction_parameter_perturbation
      t₁ t₂ r₁ r₂ s₁ s₂ u₁ u₂ R₁ R₂ S₁ S₂ a b_err c_err ρ
      hc₁_b.1 hc₂_b.1 hT hc₁_b.2.1 hc₂_b.2.1 hc₁_b.2.2 hc₂_b.2.2
      hu₁_b hu₂_b hU hR₁_b hR₂_b hS₁_b hS₂_b
      (by positivity) (by positivity) (by positivity) (by positivity)
      herr_t₁ herr_t₂ herr_r₁ herr_r₂ herr_s₁ herr_s₂ herr_w₁ herr_w₂
    have hQ_ge : 512 * (2 : ℝ) ^ B ≤ Q := pow2_q_ge_512_pow2_B N B
    have hB_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    let invB := 1 / (2 : ℝ) ^ B
    have hinvQ : 1 / Q ≤ (1 / 512 : ℝ) * invB := by
      have h1 : 1 / Q ≤ 1 / (512 * (2 : ℝ) ^ B) :=
        one_div_le_one_div_of_le (by positivity) hQ_ge
      have h2 : 1 / (512 * (2 : ℝ) ^ B) = (1 / 512 : ℝ) * invB := by dsimp [invB]; ring
      linarith
    have ha_le : a ≤ (125 / 4096 : ℝ) * invB := by
      have h := mul_le_mul_of_nonneg_left hinvQ (by norm_num : (0 : ℝ) ≤ 125 / 8)
      have heq : (125 / 8 : ℝ) * (1 / Q) = a := by dsimp [a]; ring
      linarith
    have hb_le : b_err ≤ (35 / 1536 : ℝ) * invB := by
      have h := mul_le_mul_of_nonneg_left hinvQ (by norm_num : (0 : ℝ) ≤ 35 / 3)
      have heq : (35 / 3 : ℝ) * (1 / Q) = b_err := by dsimp [b_err]; ring
      linarith
    have hc_le : c_err ≤ (79 / 512 : ℝ) * invB := by
      have h := mul_le_mul_of_nonneg_left hinvQ (by norm_num : (0 : ℝ) ≤ 79)
      have heq : 79 * (1 / Q) = c_err := by dsimp [c_err]; ring
      linarith
    have hρ_eq : ρ = (3 / 32 : ℝ) * invB := by dsimp [ρ, invB]; ring
    have h16_eq : 16 / (2 : ℝ) ^ B = 16 * invB := by dsimp [invB]; ring
    let J_true := q1RitzLiftBlock t₁ t₂ r₁ r₂
    let J_rnd := q1RitzLiftBlock u₁ u₂ R₁ R₂
    let S_true := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let S_rnd := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock u₁ u₂ R₁ R₂ S₁ S₂
    have hD_true_eq : q1SymbolRitzCorrection c₁ c₂ = J_true * S_true⁻¹ * J_trueᴴ :=
      q1_symbol_ritz_correction_eq_blocks c₁ c₂
    have hpert16 : ‖J_rnd * S_rnd⁻¹ * J_rndᴴ - q1SymbolRitzCorrection c₁ c₂‖ ≤ 16 / (2 : ℝ) ^ B := by
      rw [hD_true_eq, norm_sub_rev]
      have hinvB_nonneg : 0 ≤ invB := by dsimp [invB]; positivity
      have hnum_le : 2 * (8 * ρ + 4 * b_err) + 3 * (9 * a + 24 * b_err + 2 * c_err + 12 * ρ) ≤ 16 / (2 : ℝ) ^ B := by
        rw [hρ_eq, h16_eq]
        linarith only [ha_le, hb_le, hc_le, hinvB_nonneg]
      exact hpert.trans hnum_le
    let D_out_nz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun i k => ((((q1AngleRitzCorrectionScan N j l B d b).entries i k : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)
    calc
      ‖D_out_nz - q1SymbolRitzCorrection c₁ c₂‖ =
          ‖(D_out_nz - J_rnd * S_rnd⁻¹ * J_rndᴴ) + (J_rnd * S_rnd⁻¹ * J_rndᴴ - q1SymbolRitzCorrection c₁ c₂)‖ := by
        congr 1; abel
      _ ≤ ‖D_out_nz - J_rnd * S_rnd⁻¹ * J_rndᴴ‖ + ‖J_rnd * S_rnd⁻¹ * J_rndᴴ - q1SymbolRitzCorrection c₁ c₂‖ :=
        norm_add_le _ _
      _ ≤ (15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) + 16 / (2 : ℝ) ^ B := add_le_add hC_comb hpert16
      _ = 16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b := by ring

end

private theorem q1_block_diagonal_slice' {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (v : Qatlib.Foundations.PureStateMath.QState (A × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a, k) =
      (B k *ᵥ (fun b => v (b, k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem q1_block_diagonal_norm_le' {A K : Type*}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (B : K → Matrix A A ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_mulVec_fromVec_le (B k) (fun a => v (a, k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq,
      Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq] at hsq
    simpa only [q1_block_diagonal_slice'] using hsq
  rw [← Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq,
    ← Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs

theorem q1_alias_block_executed_correction_error (N : ℕ) [NeZero N] (B d b : ℕ) :
    ‖q1AliasBlockExecutedCorrection N B d b - q1AliasBlockCorrection N‖ ≤
      16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b ∧
    ‖q1PeriodicExecutedRitz2D N B d b - q1PeriodicRitz2D N‖ ≤
      (16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b) *
        (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by
  let ε := 16 / (2 : ℝ) ^ B + 15 / (2 : ℝ) ^ d + 4 / (2 : ℝ) ^ b
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hblock : ‖q1AliasBlockExecutedCorrection N B d b - q1AliasBlockCorrection N‖ ≤ ε := by
    unfold q1AliasBlockExecutedCorrection q1AliasBlockCorrection
    rw [← Matrix.blockDiagonal_sub]
    refine q1_block_diagonal_norm_le' _ ε hε fun k => ?_
    exact (q1_angle_executed_ritz_block_error N k.1 k.2 B d b).2.2.2.1
  refine ⟨hblock, ?_⟩
  let V := q1PeriodicAliasTransform2D N
  let D := q1PeriodicRitz2D N
  let Δ := q1AliasBlockExecutedCorrection N B d b - q1AliasBlockCorrection N
  have hu := q1_periodic_alias_transform_2d_unitary N
  have hnV : ‖V‖ ≤ 1 := Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le hu.1
  have hnVH : ‖Vᴴ‖ ≤ 1 := Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (by
    change (Vᴴ)ᴴ * Vᴴ = 1
    simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
  have hd : D = V * (Vᴴ * D * V) * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [hu.2, Matrix.mul_one, ← Matrix.mul_assoc V Vᴴ D, hu.2, Matrix.one_mul]
  have ht : Vᴴ * D * V = (q1FineEnergyScale N)⁻¹ • q1AliasBlockCorrection N := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change Vᴴ * D * V = Complex.ofReal ((q1FineEnergyScale N)⁻¹) • _
    rw [Complex.ofReal_inv]
    exact q1_periodic_alias_ritz N
  have hdiff : q1PeriodicExecutedRitz2D N B d b - D =
      V * ((q1FineEnergyScale N)⁻¹ • Δ) * Vᴴ := by
    change V * ((q1FineEnergyScale N)⁻¹ • q1AliasBlockExecutedCorrection N B d b) * Vᴴ - D =
      V * ((q1FineEnergyScale N)⁻¹ • Δ) * Vᴴ
    rw [hd, ht, ← Matrix.sub_mul, ← Matrix.mul_sub, ← smul_sub]
  have hs : 0 ≤ (q1FineEnergyScale N)⁻¹ := by
    unfold q1FineEnergyScale
    exact inv_nonneg.mpr (sq_nonneg _)
  have hscaled : ‖(q1FineEnergyScale N)⁻¹ • Δ‖ ≤ ε * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    calc
      (q1FineEnergyScale N)⁻¹ * ‖Δ‖ ≤ (q1FineEnergyScale N)⁻¹ * ε :=
        mul_le_mul_of_nonneg_left hblock hs
      _ = ε * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := by
        simp only [q1FineEnergyScale, one_div, inv_pow]; ring
  calc
    ‖q1PeriodicExecutedRitz2D N B d b - D‖ = ‖V * ((q1FineEnergyScale N)⁻¹ • Δ) * Vᴴ‖ :=
      congrArg norm hdiff
    _ ≤ (‖V‖ * ‖(q1FineEnergyScale N)⁻¹ • Δ‖) * ‖Vᴴ‖ :=
      (Matrix.l2_opNorm_mul (V * ((q1FineEnergyScale N)⁻¹ • Δ)) Vᴴ).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul V ((q1FineEnergyScale N)⁻¹ • Δ))
          (norm_nonneg Vᴴ))
    _ ≤ (1 * ‖(q1FineEnergyScale N)⁻¹ • Δ‖) * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hnV (norm_nonneg _)
      · exact hnVH
      · exact norm_nonneg _
      · positivity
    _ = ‖(q1FineEnergyScale N)⁻¹ • Δ‖ := by ring
    _ ≤ ε * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 := hscaled

end QuantumAlgorithmResearch.RitzQuantumAccess

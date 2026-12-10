module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticJointNorm
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Shared energy and weighted mixed bounds in the original packing
Formalizes the upper certificate of the sharp mixed-norm analysis.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]

private def portVec (v₀ v₁ v₂ : S → ℂ) : QuadraticPort × S → ℂ :=
  fun p => match p.1 with
    | Sum.inl i => ![v₀, v₁, v₂] i p.2
    | Sum.inr _ => 0

@[nolint unusedArguments] -- Retain the section instance parameters.
private theorem portVec_sq (v₀ v₁ v₂ : S → ℂ) :
    ‖toEuclidean_fromVec (portVec v₀ v₁ v₂)‖^2 =
      ‖toEuclidean_fromVec v₀‖^2 + ‖toEuclidean_fromVec v₁‖^2 +
        ‖toEuclidean_fromVec v₂‖^2 := by
  simp [norm_toEuclidean_fromVec_sq, portVec, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc]

private theorem portVec_action (A : Bool → Matrix S S ℂ) (v₀ v₁ v₂ : S → ℂ) :
    packingJointBlock quadraticF A *ᵥ portVec v₀ v₁ v₂ =
      portVec (2 • (A true *ᵥ v₁) + A false *ᵥ v₂) (A false *ᵥ v₀)
        (A true *ᵥ v₀) := by
  ext ⟨p, s⟩
  cases p with
  | inl i =>
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, packingJointBlock, quadraticF, portVec,
        Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
        Matrix.cons_val_two, Finset.mul_sum, mul_assoc]
  | inr u =>
    simp [Matrix.mulVec, dotProduct, packingJointBlock, portVec,
      Fintype.sum_prod_type, Fintype.sum_sum_type]

private theorem portVec_budget (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) (v₀ v₁ v₂ : S → ℂ) :
    ‖toEuclidean_fromVec (2 • (A true *ᵥ v₁) + A false *ᵥ v₂)‖^2 +
      ‖toEuclidean_fromVec (A false *ᵥ v₀)‖^2 +
      ‖toEuclidean_fromVec (A true *ᵥ v₀)‖^2 ≤
    ‖toEuclidean_fromVec v₀‖^2 + ‖toEuclidean_fromVec v₁‖^2 +
      ‖toEuclidean_fromVec v₂‖^2 := by
  have h := l2_norm_mulVec_fromVec_le (packingJointBlock quadraticF A) (portVec v₀ v₁ v₂)
  have h' := h.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  rw [one_mul] at h'
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h'
  simpa only [portVec_action, portVec_sq] using hs

/-- G135: the column constraint is derived from the full original packing. -/
theorem quadratic_column_energy (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) (v : S → ℂ) :
    ‖toEuclidean_fromVec (A false *ᵥ v)‖^2 +
      ‖toEuclidean_fromVec (A true *ᵥ v)‖^2 ≤ ‖toEuclidean_fromVec v‖^2 := by
  simpa [toEuclidean_fromVec] using portVec_budget A hM v 0 0

private theorem mixed_vector_sq (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) (lam mu : ℂ) (v : S → ℂ) :
    ‖toEuclidean_fromVec ((lam • (A false * A true) + mu • (A true * A false)) *ᵥ v)‖^2 ≤
      ‖mu‖^2 / 4 * ‖toEuclidean_fromVec (A false *ᵥ v)‖^2 +
        ‖lam‖^2 * ‖toEuclidean_fromVec (A true *ᵥ v)‖^2 := by
  have h := portVec_budget A hM 0 ((mu / 2) • (A false *ᵥ v)) (lam • (A true *ᵥ v))
  have heq : 2 • (A true *ᵥ ((mu / 2) • (A false *ᵥ v))) +
      A false *ᵥ (lam • (A true *ᵥ v)) =
      (lam • (A false * A true) + mu • (A true * A false)) *ᵥ v := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec]
    ext s
    simp only [two_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq] at h
  norm_num [toEuclidean_fromVec, norm_smul, norm_div, mul_pow, div_pow] at h ⊢
  exact h

private theorem weighted_budget (a b p q z r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hpq : p + q ≤ z) (h4q : 4 * q ≤ z)
    (hr : r ≤ b^2 / 4 * p + a^2 * q) :
    r ≤ (if b ≤ 2*a then Real.sqrt (4*a^2+3*b^2)/4 else b/2)^2 * z := by
  split_ifs with hbranch
  · have hD : 0 ≤ 4*a^2-b^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbranch)
        (show 0 ≤ 2*a+b by positivity)]
    have hbudget := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hpq)
    have hcap := mul_nonneg hD (sub_nonneg.mpr h4q)
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4*a^2+3*b^2)]
    norm_num
    nlinarith only [hr, hbudget, hcap]
  · have hD : 0 ≤ b^2-4*a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hbranch)))
        (show 0 ≤ b+2*a by positivity)]
    have hbudget := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hpq)
    have hgap := mul_nonneg hD hq
    nlinarith only [hr, hbudget, hgap]

/-- The coefficient bound is nonnegative, including the zero pair. -/
theorem quadratic_mixed_bound_nonneg (lam mu : ℂ) : 0 ≤ quadraticMixedBound lam mu := by
  unfold quadraticMixedBound
  split_ifs <;> positivity

/-- G136: the source's sharp weighted upper bound holds on every finite original domain. -/
theorem quadratic_mixed_bound (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) (lam mu : ℂ) :
    ‖lam • (A false * A true) + mu • (A true * A false)‖ ≤
      quadraticMixedBound lam mu := by
  apply l2_opNorm_le_of_mulVec_le (quadratic_mixed_bound_nonneg lam mu)
  intro v
  have hy := (l2_norm_mulVec_fromVec_le (A true) v).trans
    (mul_le_mul_of_nonneg_right (quadratic_letter_bounds A hM).2 (norm_nonneg _))
  have hy2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hy
  have hcap : 4 * ‖toEuclidean_fromVec (A true *ᵥ v)‖^2 ≤
      ‖toEuclidean_fromVec v‖^2 := by nlinarith only [hy2]
  have hs := weighted_budget ‖lam‖ ‖mu‖
    (‖toEuclidean_fromVec (A false *ᵥ v)‖^2)
    (‖toEuclidean_fromVec (A true *ᵥ v)‖^2) (‖toEuclidean_fromVec v‖^2)
    (‖toEuclidean_fromVec
      ((lam • (A false * A true) + mu • (A true * A false)) *ᵥ v)‖^2)
    (norm_nonneg _) (norm_nonneg _) (sq_nonneg _) (quadratic_column_energy A hM v)
    hcap (mixed_vector_sq A hM lam mu v)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (quadratic_mixed_bound_nonneg lam mu)
    (norm_nonneg _))).mp
  simpa only [mul_pow, quadraticMixedBound] using hs

end
end QuantumAlgorithmResearch.MultivarNorm

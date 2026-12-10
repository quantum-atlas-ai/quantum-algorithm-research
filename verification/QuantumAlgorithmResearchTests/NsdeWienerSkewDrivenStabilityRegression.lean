module

public import QuantumAlgorithmResearch.NsdeWiener.SkewDrivenStability

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Strict consumer for a noisy angular drive with nonlinear feedback
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSkewDrivenStabilityRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

/-- A skew rotation with both a scalar external drive and state-dependent
speed has the reference decay rate and a cross term controlled by the input error. -/
theorem angular_feedback_reference_decay
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L J : V →ₗ[ℝ] V) (speed : V →ₗ[ℝ] ℝ) (b β V₀ t : ℝ)
    (hβ : 0 ≤ β)
    (hdamping : ∀ d, ⟪d, L d⟫_ℝ ≤ -b * ‖d‖ ^ 2)
    (hskew : ∀ z, ⟪z, J z⟫_ℝ = 0)
    (hJ : ∀ z, ‖J z‖ ≤ ‖z‖) (hspeed : ∀ z, |speed z| ≤ β * ‖z‖)
    (u uRef : ℝ) (v vRef : V) (hRef : ‖vRef‖ ≤ V₀ * Real.exp (-b * t)) :
    ⟪v - vRef, (L v + speed v • J v + u • J v) -
      (L vRef + speed vRef • J vRef + uRef • J vRef)⟫_ℝ ≤
        (β * (V₀ * Real.exp (-b * t)) - b) * ‖v - vRef‖ ^ 2 +
          (V₀ * Real.exp (-b * t)) * |u - uRef| * ‖v - vRef‖ := by
  let S : ℝ →ₗ[ℝ] V →ₗ[ℝ] V := (LinearMap.lsmul ℝ V).compl₂ J
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] V := S.comp speed
  have hS_apply (c : ℝ) (z : V) : S c z = c • J z := by simp [S]
  have hQ_apply (y z : V) : Q y z = speed y • J z := by simp [Q, hS_apply]
  have hS_skew (c : ℝ) (z : V) : ⟪z, S c z⟫_ℝ = 0 := by
    rw [hS_apply, real_inner_smul_right, hskew, mul_zero]
  have hQ_energy (z : V) : ⟪z, Q z z⟫_ℝ = 0 := by
    rw [hQ_apply, real_inner_smul_right, hskew, mul_zero]
  have hS_bound (c : ℝ) (z : V) : ‖S c z‖ ≤ 1 * ‖c‖ * ‖z‖ := by
    rw [hS_apply, norm_smul, one_mul]
    exact mul_le_mul_of_nonneg_left (hJ z) (norm_nonneg c)
  have hQ_bound (z : V) : ‖Q z z‖ ≤ β * ‖z‖ ^ 2 := by
    calc
      ‖Q z z‖ = |speed z| * ‖J z‖ := by rw [hQ_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ (β * ‖z‖) * ‖z‖ :=
        mul_le_mul (hspeed z) (hJ z) (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))
      _ = β * ‖z‖ ^ 2 := by ring
  have h := skew_driven_drift_one_sided L Q S b β 1 hdamping hQ_energy hQ_bound
    hS_skew hS_bound u uRef v vRef
  have hrate := sub_le_sub_right (mul_le_mul_of_nonneg_left hRef hβ) b
  have hinput := mul_le_mul_of_nonneg_right hRef (abs_nonneg (u - uRef))
  calc
    _ ≤ (β * ‖vRef‖ - b) * ‖v - vRef‖ ^ 2 + ‖vRef‖ * |u - uRef| * ‖v - vRef‖ := by
      simpa only [hQ_apply, hS_apply, one_mul, Real.norm_eq_abs] using h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hrate (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hinput (norm_nonneg _))

end QuantumAlgorithmResearchTests.NsdeWienerSkewDrivenStabilityRegression

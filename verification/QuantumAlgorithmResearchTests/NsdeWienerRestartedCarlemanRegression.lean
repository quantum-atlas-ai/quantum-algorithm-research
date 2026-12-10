module

public import QuantumAlgorithmResearch.NsdeWiener.RestartedCarleman

public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the energy-preserving restarted drift

Multiplying a skew linear field by a bounded linear functional gives the
nonlinear drift used by this consumer.
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRestartedCarlemanRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

/-- A skew linear field with a state-dependent speed satisfies the restarted
drift bound on the exact reference ball. It places no radius bound on the
other checkpoint. -/
theorem skew_field_reference_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L J : E →ₗ[ℝ] E) (speed : E →ₗ[ℝ] ℝ) (a R : ℝ)
    (hdamping : ∀ d, ⟪d, L d⟫_ℝ ≤ -a * ‖d‖ ^ 2)
    (hskew : ∀ z, ⟪z, J z⟫_ℝ = 0)
    (hJ : ∀ z, ‖J z‖ ≤ ‖z‖) (hspeed : ∀ z, |speed z| ≤ ‖z‖)
    (x y forcing : E) (hy : ‖y‖ ≤ R) :
    ⟪x - y, (L x + speed x • J x + forcing) - (L y + speed y • J y + forcing)⟫_ℝ ≤
      (R - a) * ‖x - y‖ ^ 2 := by
  let Q : E →ₗ[ℝ] E →ₗ[ℝ] E := ((LinearMap.lsmul ℝ E).compl₂ J).comp speed
  have hQ (u v : E) : Q u v = speed u • J v := by simp [Q]
  have henergy (z : E) : ⟪z, Q z z⟫_ℝ = 0 := by
    rw [hQ, real_inner_smul_right, hskew, mul_zero]
  have hquadratic (z : E) : ‖Q z z‖ ≤ 1 * ‖z‖ ^ 2 := by
    calc
      ‖Q z z‖ = |speed z| * ‖J z‖ := by rw [hQ, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖ * ‖z‖ := mul_le_mul (hspeed z) (hJ z) (norm_nonneg _) (norm_nonneg _)
      _ = 1 * ‖z‖ ^ 2 := by ring
  have h := restarted_drift_one_sided L Q a 1 hdamping henergy hquadratic x y forcing
  calc
    _ ≤ (‖y‖ - a) * ‖x - y‖ ^ 2 := by simpa only [hQ, one_mul] using h
    _ ≤ (R - a) * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hy _) (sq_nonneg _)

end QuantumAlgorithmResearchTests.NsdeWienerRestartedCarlemanRegression

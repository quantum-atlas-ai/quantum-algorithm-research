module

public import QuantumAlgorithmResearch.NsdeWiener.RestartedCarleman

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!

# Reference stability under a skew linear drive

Skew dependence on the driver cancels in the energy of the response error.
Only the driver difference remains, multiplied by the reference response.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped InnerProductSpace

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-sided error of the nonlinear response is independent of the
magnitude of the driver. Its cross error scales with the reference response. -/
public theorem skew_driven_drift_one_sided
    (L : V →ₗ[ℝ] V) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (S : U →ₗ[ℝ] V →ₗ[ℝ] V) (b β σ : ℝ)
    (hdamping : ∀ d, ⟪d, L d⟫_ℝ ≤ -b * ‖d‖ ^ 2)
    (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hQ : ∀ d, ‖Q d d‖ ≤ β * ‖d‖ ^ 2)
    (hskew : ∀ u z, ⟪z, S u z⟫_ℝ = 0)
    (hS : ∀ u z, ‖S u z‖ ≤ σ * ‖u‖ * ‖z‖)
    (u uRef : U) (v vRef : V) :
    ⟪v - vRef, (L v + Q v v + S u v) -
      (L vRef + Q vRef vRef + S uRef vRef)⟫_ℝ ≤
      (β * ‖vRef‖ - b) * ‖v - vRef‖ ^ 2 +
        σ * ‖vRef‖ * ‖u - uRef‖ * ‖v - vRef‖ := by
  have hsplit :
      (L v + Q v v + S u v) - (L vRef + Q vRef vRef + S uRef vRef) =
        ((L v + Q v v) - (L vRef + Q vRef vRef)) +
          (S u (v - vRef) + S (u - uRef) vRef) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have hbase :
      ⟪v - vRef, (L v + Q v v) - (L vRef + Q vRef vRef)⟫_ℝ ≤
        (β * ‖vRef‖ - b) * ‖v - vRef‖ ^ 2 := by
    simpa only [add_zero] using
      restarted_drift_one_sided L Q b β hdamping henergy hQ v vRef (0 : V)
  have hcross :
      ⟪v - vRef, S (u - uRef) vRef⟫_ℝ ≤
        σ * ‖vRef‖ * ‖u - uRef‖ * ‖v - vRef‖ := by
    calc
      _ ≤ ‖v - vRef‖ * ‖S (u - uRef) vRef‖ := real_inner_le_norm _ _
      _ ≤ ‖v - vRef‖ * (σ * ‖u - uRef‖ * ‖vRef‖) :=
        mul_le_mul_of_nonneg_left (hS (u - uRef) vRef) (norm_nonneg (v - vRef))
      _ = _ := by ring
  simp only [hsplit, inner_add_right, hskew, zero_add]
  exact add_le_add hbase hcross

end QuantumAlgorithmResearch.NsdeWiener

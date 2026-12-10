module

public import QuantumAlgorithmResearch.NsdeWiener.RestartedCarleman

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!

# A frozen drift estimate for the Wiener grid

The additive Itô comparison freezes the quadratic drift at the true left
endpoint. Only the resulting linear action is applied to the signed cell
area. The rest is bounded by the product of the within-cell state motion
and the forcing error, together with the squared forcing error.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting the linearized effect of a perturbation at a frozen
reference bounds the quadratic drift error in terms of two local increments. -/
public theorem norm_frozen_quadratic_drift_error
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (β : ℝ)
    (hQ : ∀ x y, ‖Q x y‖ ≤ β * ‖x‖ * ‖y‖) (x y u : E) :
    ‖(L (x + u) + Q (x + u) (x + u) - (L x + Q x x)) -
        (L u + Q y u + Q u y)‖ ≤
      (2 * β * ‖x - y‖ + β * ‖u‖) * ‖u‖ := by
  have remainder :
      (L (x + u) + Q (x + u) (x + u) - (L x + Q x x)) -
        (L u + Q y u + Q u y) =
      Q (x - y) u + Q u (x - y) + Q u u := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  rw [remainder]
  calc
    _ ≤ (‖Q (x - y) u‖ + ‖Q u (x - y)‖) + ‖Q u u‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (β * ‖x - y‖ * ‖u‖ + β * ‖u‖ * ‖x - y‖) + β * ‖u‖ * ‖u‖ :=
      add_le_add (add_le_add (hQ (x - y) u) (hQ u (x - y))) (hQ u u)
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener

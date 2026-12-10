module

public import QuantumAlgorithmResearch.NsdeWiener.BalancedWienerDrift

import Mathlib.Tactic.Abel

/-!
# Strict consumers for balanced random drift
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBalancedWienerDriftRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup U] [Module ℝ U]

/-- The balanced drift pairs with the translated state exactly as the
linear damping does, even though the random coefficient may be unbounded. -/
theorem balanced_shift_preserves_radial_drift
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (G sigma : U →ₗ[ℝ] E)
    (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hbalance : ∀ w, L (G w) + sigma w = 0)
    (horth : ∀ w z, ⟪G w, Q z z⟫_ℝ = 0) (w : U) (y : E) :
    ⟪y, L (y + G w) + Q (y + G w) (y + G w) + sigma w⟫_ℝ = ⟪y, L y⟫_ℝ := by
  obtain ⟨hpure, hskew⟩ := orthogonal_quadratic_translation Q henergy (G w) (horth w)
  have hcancel : L (G w) = -(sigma w) := by
    calc
      _ = (L (G w) + sigma w) - sigma w := by abel
      _ = _ := by rw [hbalance w, zero_sub]
  have hsplit : L (y + G w) + Q (y + G w) (y + G w) + sigma w =
      (L y + Q y y) + (Q (G w) y + Q y (G w)) := by
    simp only [map_add, LinearMap.add_apply, hpure, add_zero, hcancel]
    abel
  calc
    _ = ⟪y, L y + Q y y⟫_ℝ + ⟪y, Q (G w) y + Q y (G w)⟫_ℝ := by
      rw [hsplit, inner_add_right]
    _ = _ := by rw [hskew y, add_zero, inner_add_right, henergy y, add_zero]

/-- A physical restart compared with a true shifted reference incurs
only the forcing difference and the norm of the translated reference. -/
theorem balanced_wiener_checkpoint_error
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (G sigma : U →ₗ[ℝ] E) (a beta : ℝ)
    (hdamping : ∀ z, ⟪z, L z⟫_ℝ ≤ -a * ‖z‖ ^ 2)
    (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hquadratic : ∀ z, ‖Q z z‖ ≤ beta * ‖z‖ ^ 2)
    (horth : ∀ w z, ⟪G w, Q z z⟫_ℝ = 0) (x y : E) (w wRef : U) :
    ⟪x - (y + G wRef),
      (L x + Q x x + sigma w) -
        (L (y + G wRef) + Q (y + G wRef) (y + G wRef) + sigma wRef)⟫_ℝ ≤
      (beta * ‖y‖ - a) * ‖x - (y + G wRef)‖ ^ 2 +
        ‖x - (y + G wRef)‖ * ‖sigma (w - wRef)‖ := by
  simpa only [add_sub_cancel_right, map_sub] using
    balanced_forcing_drift_one_sided L Q a beta hdamping henergy hquadratic
      x (y + G wRef) (G wRef) (sigma w) (sigma wRef) (horth wRef)

end QuantumAlgorithmResearchTests.NsdeWienerBalancedWienerDriftRegression

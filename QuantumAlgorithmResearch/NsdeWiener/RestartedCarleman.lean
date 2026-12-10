module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# One-sided stability for restarted Carleman truncation

Energy cancellation bounds the drift difference using the norm of the reference
trajectory alone. In the restarted scheme this is the exact solution, whereas
the numerical checkpoints may lie in a larger invariant ball.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarizing the cubic energy identity gives a difference formula with
only the reference point in the remaining coefficient. -/
public theorem quadratic_energy_difference
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0) (x y : E) :
    ⟪x - y, Q x x - Q y y⟫_ℝ = -⟪y, Q (x - y) (x - y)⟫_ℝ := by
  have balance (d : E) :
      ⟪d, Q y d⟫_ℝ + ⟪d, Q d y⟫_ℝ + ⟪y, Q d d⟫_ℝ = 0 := by
    have hplus := henergy (y + d)
    have hminus := henergy (y - d)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at hplus hminus
    linarith only [hplus, hminus, henergy y]
  let d := x - y
  have hx : x = y + d := by
    dsimp [d]
    abel
  change ⟪d, Q x x - Q y y⟫_ℝ = -⟪y, Q d d⟫_ℝ
  rw [hx]
  simp only [map_add, LinearMap.add_apply, inner_sub_right, inner_add_right]
  linarith only [balance d, henergy d]

/-- For two states with the same forcing, an energy-preserving quadratic drift
has a one-sided bound depending on the reference state and the linear damping. -/
public theorem restarted_drift_one_sided
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (a β : ℝ)
    (hdamping : ∀ d, ⟪d, L d⟫_ℝ ≤ -a * ‖d‖ ^ 2)
    (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hquadratic : ∀ d, ‖Q d d‖ ≤ β * ‖d‖ ^ 2) (x y forcing : E) :
    ⟪x - y, (L x + Q x x + forcing) - (L y + Q y y + forcing)⟫_ℝ ≤
      (β * ‖y‖ - a) * ‖x - y‖ ^ 2 := by
  have hsplit :
      (L x + Q x x + forcing) - (L y + Q y y + forcing) =
        L (x - y) + (Q x x - Q y y) := by
    rw [map_sub]
    abel
  rw [hsplit, inner_add_right, quadratic_energy_difference Q henergy]
  have hnonlinear : -⟪y, Q (x - y) (x - y)⟫_ℝ ≤ ‖y‖ * (β * ‖x - y‖ ^ 2) := by
    calc
      -⟪y, Q (x - y) (x - y)⟫_ℝ ≤ ‖y‖ * ‖Q (x - y) (x - y)‖ := by
        simpa only [inner_neg_right, norm_neg] using
          real_inner_le_norm y (-Q (x - y) (x - y))
      _ ≤ ‖y‖ * (β * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquadratic (x - y)) (norm_nonneg y)
  calc
    _ ≤ (-a) * ‖x - y‖ ^ 2 + ‖y‖ * (β * ‖x - y‖ ^ 2) :=
      add_le_add (hdamping (x - y)) hnonlinear
    _ = (β * ‖y‖ - a) * ‖x - y‖ ^ 2 := by ring

end QuantumAlgorithmResearch.NsdeWiener

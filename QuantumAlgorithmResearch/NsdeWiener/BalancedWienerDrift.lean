module

public import QuantumAlgorithmResearch.NsdeWiener.RestartedCarleman

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Balancing Wiener drift in a quadratic energy-preserving system

When the balance directions are orthogonal to the quadratic outputs,
translation along those directions contributes a skew linear term.
The same orthogonality removes the balance direction from the one-sided
physical error estimate under unequal forcings.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality to the quadratic outputs eliminates the pure translated
quadratic term and makes the mixed linear term vanish in the radial energy. -/
public theorem orthogonal_quadratic_translation
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (g : E) (horth : ∀ z, ⟪g, Q z z⟫_ℝ = 0) :
    Q g g = 0 ∧ ∀ z, ⟪z, Q g z + Q z g⟫_ℝ = 0 := by
  have hdiag (z : E) : ⟪z, Q g g⟫_ℝ = 0 := by
    have h := quadratic_energy_difference Q henergy (z + g) z
    rw [show z + g - z = g by abel, inner_sub_right, horth (z + g), horth z, sub_self] at h
    linarith only [h]
  have hpure : Q g g = 0 := inner_self_eq_zero.mp (hdiag (Q g g))
  refine ⟨hpure, ?_⟩
  intro z
  have h := quadratic_energy_difference Q henergy (g + z) g
  rw [show g + z - g = z by abel, horth z, neg_zero, hpure, sub_zero] at h
  simp only [map_add, LinearMap.add_apply, inner_add_right, hpure, inner_zero_right] at h
  rw [inner_add_right]
  linarith only [h, henergy z]

/-- For unequal additive forcings, the one-sided error coefficient depends
on the translated reference state whenever the removed direction is
orthogonal to the quadratic outputs. -/
public theorem balanced_forcing_drift_one_sided
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (a beta : ℝ)
    (hdamping : ∀ d, ⟪d, L d⟫_ℝ ≤ -a * ‖d‖ ^ 2)
    (henergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hquadratic : ∀ d, ‖Q d d‖ ≤ beta * ‖d‖ ^ 2)
    (x y g fx fy : E) (horth : ∀ z, ⟪g, Q z z⟫_ℝ = 0) :
    ⟪x - y, (L x + Q x x + fx) - (L y + Q y y + fy)⟫_ℝ ≤
      (beta * ‖y - g‖ - a) * ‖x - y‖ ^ 2 + ‖x - y‖ * ‖fx - fy‖ := by
  let d := x - y
  have hsplit : (L x + Q x x + fx) - (L y + Q y y + fy) =
      (L d + (Q x x - Q y y)) + (fx - fy) := by
    dsimp [d]
    rw [map_sub]
    abel
  have hpolar : ⟪d, Q x x - Q y y⟫_ℝ = -⟪y, Q d d⟫_ℝ :=
    quadratic_energy_difference Q henergy x y
  have href : ⟪y - g, Q d d⟫_ℝ = ⟪y, Q d d⟫_ℝ := by
    rw [inner_sub_left, horth d, sub_zero]
  have hnonlinear : -⟪y - g, Q d d⟫_ℝ ≤ ‖y - g‖ * (beta * ‖d‖ ^ 2) := by
    calc
      _ ≤ ‖y - g‖ * ‖Q d d‖ := by
        simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (y - g) (-Q d d)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hquadratic d) (norm_nonneg _)
  change ⟪d, (L x + Q x x + fx) - (L y + Q y y + fy)⟫_ℝ ≤ _
  calc
    _ = (⟪d, L d⟫_ℝ + ⟪d, Q x x - Q y y⟫_ℝ) + ⟪d, fx - fy⟫_ℝ := by
      simp only [hsplit, inner_add_right]
    _ = (⟪d, L d⟫_ℝ + -⟪y - g, Q d d⟫_ℝ) + ⟪d, fx - fy⟫_ℝ := by
      rw [hpolar, href]
    _ ≤ (-a * ‖d‖ ^ 2 + ‖y - g‖ * (beta * ‖d‖ ^ 2)) + ‖d‖ * ‖fx - fy‖ :=
      add_le_add (add_le_add (hdamping d) hnonlinear) (real_inner_le_norm _ _)
    _ = _ := by
      change _ = (beta * ‖y - g‖ - a) * ‖d‖ ^ 2 + ‖d‖ * ‖fx - fy‖
      ring

end QuantumAlgorithmResearch.NsdeWiener

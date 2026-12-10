module

public import QuantumAlgorithmResearch.NsdeWiener.RestartedCarleman

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Directional quadratic certificates for Wiener drift

Completing the energy square in the covariance-dependent metric keeps
the quadratic output direction in the integrated stability criterion.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise drift certificate is equivalent to a quadratic bound
on the solution of the metric equation. The minimizing shift attains
the bound and identifies the obstruction when the certificate fails. -/
public theorem directional_quadratic_drift_iff
    (K : E →ₗ[ℝ] E) (q v : E) (base : ℝ)
    (hSym : ∀ x y, ⟪x, K y⟫_ℝ = ⟪y, K x⟫_ℝ)
    (hNonneg : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ) (hSolve : K v = q) :
    (∀ x, base - ⟪x, K x⟫_ℝ - ⟪x, q⟫_ℝ ≤ 0) ↔ ⟪v, q⟫_ℝ ≤ -4 * base := by
  have hCross (x : E) : ⟪v, K x⟫_ℝ = ⟪x, q⟫_ℝ := by
    rw [← hSolve]
    exact hSym v x
  have hSquare (x : E) :
      ⟪x + (1 / 2 : ℝ) • v, K (x + (1 / 2 : ℝ) • v)⟫_ℝ =
        ⟪x, K x⟫_ℝ + ⟪x, q⟫_ℝ + ⟪v, q⟫_ℝ / 4 := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hSolve, hCross]
    ring
  constructor
  · intro hDrift
    have hAtMin := hDrift (-(1 / 2 : ℝ) • v)
    have hAtSquare := hSquare (-(1 / 2 : ℝ) • v)
    have hZero : (-(1 / 2 : ℝ) • v) + (1 / 2 : ℝ) • v = 0 := by
      rw [← add_smul]
      norm_num
    rw [hZero, inner_zero_left] at hAtSquare
    linarith only [hAtMin, hAtSquare]
  · intro hBound x
    have hEnergy := hNonneg (x + (1 / 2 : ℝ) • v)
    rw [hSquare] at hEnergy
    linarith only [hEnergy, hBound]

/-- The exact one-sided quadratic drift depends on its displacement
direction and the shifted reference state. A shift orthogonal to all
quadratic outputs leaves this identity invariant. -/
public theorem quadratic_reference_direction_identity
    (L D : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hDamp : ∀ d, ⟪d, L d⟫_ℝ = -⟪d, D d⟫_ℝ)
    (hEnergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (x y g : E) (hOrth : ∀ z, ⟪g, Q z z⟫_ℝ = 0) :
    ⟪y - x, (L y + Q y y) - (L x + Q x x)⟫_ℝ =
      -⟪y - x, D (y - x)⟫_ℝ - ⟪x - g, Q (y - x) (y - x)⟫_ℝ := by
  let d := y - x
  have hSplit : (L y + Q y y) - (L x + Q x x) = L d + (Q y y - Q x x) := by
    dsimp only [d]
    rw [map_sub]
    abel
  have hRef : ⟪x - g, Q d d⟫_ℝ = ⟪x, Q d d⟫_ℝ := by
    rw [inner_sub_left, hOrth d, sub_zero]
  have hPolar : ⟪d, Q y y - Q x x⟫_ℝ = -⟪x, Q d d⟫_ℝ :=
    quadratic_energy_difference Q hEnergy y x
  change ⟪d, (L y + Q y y) - (L x + Q x x)⟫_ℝ = -⟪d, D d⟫_ℝ - ⟪x - g, Q d d⟫_ℝ
  rw [hSplit, inner_add_right, hDamp d, hPolar, hRef]
  ring

end QuantumAlgorithmResearch.NsdeWiener

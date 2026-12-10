module

public import QuantumAlgorithmResearch.NsdeWiener.TriangularCarleman

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers of the triangular Carleman projection

The polynomial forcing case has a nonzero quadratic contribution and can
be checked independently of stochastic path construction.
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTriangularCarlemanRegression

open Set QuantumAlgorithmResearch.NsdeWiener

/-- A genuinely nonlinear forced instance has all three nonconstant lifted
coordinates equal to one at the final time. -/
theorem polynomial_forcing_terminal
    {u q v : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (-u t + (2 * t + t ^ 2)) (Icc 0 1) t)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt q (-(2 : ℝ) * q t + 2 * (2 * t + t ^ 2) * u t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v (-v t + 5 * q t + t ^ 5) (Icc 0 1) t)
    (hu₀ : u 0 = 0) (hq₀ : q 0 = 0) (hv₀ : v 0 = 0) :
    u 1 = 1 ∧ q 1 = 1 ∧ v 1 = 1 := by
  have hx : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => s ^ 2) (-t ^ 2 + (2 * t + t ^ 2)) (Icc 0 1) t := by
    intro t _
    convert (hasDerivWithinAt_pow (s := Icc (0 : ℝ) 1) 2 t) using 1
    ring
  have hy : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => s ^ 5) (-t ^ 5 + 5 * (t ^ 2) ^ 2 + t ^ 5)
        (Icc 0 1) t := by
    intro t _
    convert (hasDerivWithinAt_pow (s := Icc (0 : ℝ) 1) 5 t) using 1
    ring
  have h := triangular_carleman_exact
    (a := 1) (b := 1) (γ := 5) (f := fun t => 2 * t + t ^ 2) (g := fun t => t ^ 5)
    (fun t ht => by simpa only [neg_mul, one_mul] using hx t ht)
    (fun t ht => by simpa only [neg_mul, one_mul] using hy t ht)
    (fun t ht => by simpa only [neg_mul, one_mul] using hu t ht)
    (fun t ht => by simpa only [mul_one] using hq t ht)
    (fun t ht => by simpa only [neg_mul, one_mul] using hv t ht)
    (by norm_num [hu₀]) (by norm_num [hq₀]) (by norm_num [hv₀]) 1 (by simp)
  simpa using h

/-- The same instance at its final time satisfies the literal scaled
quadratic-form bound used by the dissipative simulation. -/
theorem polynomial_forcing_shifted_energy (u₀ u₁ u₂ u₃ : ℝ) :
    u₀ * (-2 * u₀) + u₁ * (3 / 4 * u₀ - 3 * u₁) +
      u₂ * (3 / 2 * u₁ - 4 * u₂) + u₃ * (1 / 82 * u₀ + 40 / 41 * u₂ - 3 * u₃) ≤ 0 := by
  have h := triangular_carleman_shifted_dissipative
    (T := 1) (a := 1) (b := 1) (f := 3) (g := 1) (γ := 5) (B := 4) (C := 82)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) u₀ u₁ u₂ u₃
  convert h using 1
  ring

/-- In an additive Itô cell the full quadratic downstream row differs from
midpoint substitution by the signed coefficient times the squared increment. -/
theorem ito_downstream_cell_average_gap (l r σ γ ξ : ℝ) :
    (∫ u in (0 : ℝ)..1, γ * (ξ + σ * (l + (r - l) * u)) ^ 2) -
        γ * (ξ + σ * ((l + r) / 2)) ^ 2 =
      γ * σ ^ 2 * (r - l) ^ 2 / 12 := by
  have h :
      (∫ u in (0 : ℝ)..1, γ * (ξ + σ * (l + (r - l) * u)) ^ 2) =
        ∫ u in (0 : ℝ)..1, γ * ξ ^ 2 + (2 * γ * ξ * σ) * (l + (r - l) * u) +
          (γ * σ ^ 2) * (l + (r - l) * u) ^ 2 :=
    intervalIntegral.integral_congr (fun u _ => by ring)
  rw [h, triangular_quadratic_cell_average]
  ring

end QuantumAlgorithmResearchTests.NsdeWienerTriangularCarlemanRegression

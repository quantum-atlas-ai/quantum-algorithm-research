module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Division-free perturbation of a single boundary factor

The smooth profile is approximated before the boundary factor is multiplied
back.  No division by the approximate factor is used, including at either
boundary root.  The residual and the actual filter's L2 unitarity defect refer
to the same polynomial output.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

private theorem circle_distance_le_two (z t : ℂ) (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) :
    ‖z - t‖ ≤ 2 := by
  simpa only [hz, ht, one_add_one_eq_two] using norm_sub_le z t

private theorem circle_squared_factor_error (z t s : ℂ) (ρ : ℝ)
    (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) (hs : ‖s‖ = 1)
    (hst : ‖s - t‖ ≤ ρ) (hρ : 0 ≤ ρ) :
    |‖z - s‖ ^ 2 - ‖z - t‖ ^ 2| ≤ 4 * ρ := by
  have hds := circle_distance_le_two z s hz hs
  have hdt := circle_distance_le_two z t hz ht
  have hdiff : |‖z - s‖ - ‖z - t‖| ≤ ρ := by
    calc
      |‖z - s‖ - ‖z - t‖| ≤ ‖(z - s) - (z - t)‖ :=
        abs_norm_sub_norm_le (z - s) (z - t)
      _ = ‖s - t‖ := by
        rw [show (z - s) - (z - t) = t - s by ring, norm_sub_rev]
      _ ≤ ρ := hst
  have hsum : ‖z - s‖ + ‖z - t‖ ≤ 4 := by linarith
  have hsum0 : 0 ≤ ‖z - s‖ + ‖z - t‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |‖z - s‖ ^ 2 - ‖z - t‖ ^ 2| =
        |(‖z - s‖ - ‖z - t‖) * (‖z - s‖ + ‖z - t‖)| := by
      congr 1
      ring
    _ = |‖z - s‖ - ‖z - t‖| * (‖z - s‖ + ‖z - t‖) := by
      rw [abs_mul, abs_of_nonneg hsum0]
    _ ≤ ρ * (‖z - s‖ + ‖z - t‖) :=
      mul_le_mul_of_nonneg_right hdiff hsum0
    _ ≤ ρ * 4 := mul_le_mul_of_nonneg_left hsum hρ
    _ = 4 * ρ := by ring

/-- The complete frozen G1 contract: perturbing the root and the squared
profile gives a uniform residual, and the same actual filter has exactly
that scalar residual as its L2 unitarity defect. -/
theorem root_profile_perturbation :
    ∀ (P R : Polynomial ℂ) (t s : ℂ) (H : ℂ → ℝ) (B ε ρ : ℝ),
      ‖t‖ = 1 → ‖s‖ = 1 → ‖s - t‖ ≤ ρ →
      0 ≤ B → 0 ≤ ε → 0 ≤ ρ →
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - t‖ ^ 2 * H z = 1) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ H z ∧ H z ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - H z| ≤ ε) →
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual P ((X - C s) * R) z ≤ 4 * ε + 4 * B * ρ ∧
        ‖(circleCompletion P ((X - C s) * R) z)ᴴ *
            circleCompletion P ((X - C s) * R) z - 1‖ ≤ 4 * ε + 4 * B * ρ := by
  intro P R t s H B ε ρ ht hs hst _hB _hε hρ hdef hH happ z hz
  have hds := circle_distance_le_two z s hz hs
  have hds0 : 0 ≤ ‖z - s‖ := norm_nonneg _
  have hsq : ‖z - s‖ ^ 2 ≤ 4 := by nlinarith
  have hroot := circle_squared_factor_error z t s ρ hz ht hs hst hρ
  have hprofile := happ z hz
  obtain ⟨hH0, hHB⟩ := hH z hz
  have hid : ‖P.eval z‖ ^ 2 = 1 - ‖z - t‖ ^ 2 * H z := by
    linarith [hdef z hz]
  have hres : circleResidual P ((X - C s) * R) z =
      |‖z - s‖ ^ 2 * (‖R.eval z‖ ^ 2 - H z) +
        (‖z - s‖ ^ 2 - ‖z - t‖ ^ 2) * H z| := by
    unfold circleResidual
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
    rw [hid]
    congr 1
    ring
  have hfirst : ‖z - s‖ ^ 2 * |‖R.eval z‖ ^ 2 - H z| ≤ 4 * ε :=
    mul_le_mul hsq hprofile (abs_nonneg _) (by norm_num)
  have hsecond : |‖z - s‖ ^ 2 - ‖z - t‖ ^ 2| * H z ≤ (4 * ρ) * B :=
    mul_le_mul hroot hHB hH0 (mul_nonneg (by norm_num) hρ)
  have hbound : circleResidual P ((X - C s) * R) z ≤ 4 * ε + 4 * B * ρ := by
    calc
      circleResidual P ((X - C s) * R) z =
          |‖z - s‖ ^ 2 * (‖R.eval z‖ ^ 2 - H z) +
            (‖z - s‖ ^ 2 - ‖z - t‖ ^ 2) * H z| := hres
      _ ≤ |‖z - s‖ ^ 2 * (‖R.eval z‖ ^ 2 - H z)| +
          |(‖z - s‖ ^ 2 - ‖z - t‖ ^ 2) * H z| := abs_add_le _ _
      _ = ‖z - s‖ ^ 2 * |‖R.eval z‖ ^ 2 - H z| +
          |‖z - s‖ ^ 2 - ‖z - t‖ ^ 2| * H z := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hH0]
      _ ≤ 4 * ε + (4 * ρ) * B := add_le_add hfirst hsecond
      _ = 4 * ε + 4 * B * ρ := by ring
  refine ⟨hbound, ?_⟩
  rw [circleCompletion_unitarity_defect_eq_residual]
  exact hbound

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

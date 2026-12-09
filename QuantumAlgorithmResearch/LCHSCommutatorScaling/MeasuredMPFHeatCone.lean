module

public import Mathlib.Analysis.Complex.Norm
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap

import Mathlib.Tactic.Ring

public section

/-!

# Positive real drift in a complex heat direction
-/

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatCone

/-- For a complex heat direction with positive real part, absorb the
linear gap-weighted transverse term into the real loss drift. The
quadratic field scale is multiplied by the squared modulus of the
direction divided by its real part. A quadratic remainder linear in
the modulus fits into the same bound. -/
theorem heat_parameter_form_le {I : Type*} [Fintype I]
    (gap field : I → I → ℝ) (D f : I → ℝ)
    (ζ : ℂ) (x C R : ℝ) (hζ : 0 < ζ.re) (hR : 0 ≤ R)
    (hgap : ∀ i j, 0 ≤ gap i j)
    (hout : ∀ i, (∑ j, gap i j) ≤ 2 * D i)
    (hin : ∀ j, (∑ i, gap i j * field i j ^ 2) ≤ C) :
    (∑ i, ∑ j, gap i j * (2 * (‖ζ‖ * x) * |field i j| * |f i| * |f j|)) -
        ζ.re * (∑ i, D i * f i ^ 2) +
        R * ‖ζ‖ * x ^ 2 * (∑ i, f i ^ 2) ≤
      (2 * C + R) * (ζ.re + ζ.im ^ 2 / ζ.re) * x ^ 2 * (∑ i, f i ^ 2) := by
  let H := ‖ζ‖ ^ 2 / ζ.re
  have hcoef : H = ζ.re + ζ.im ^ 2 / ζ.re := by
    change ‖ζ‖ ^ 2 / ζ.re = _
    rw [Complex.sq_norm, Complex.normSq_apply, add_div, mul_div_cancel_right₀ _ hζ.ne',
      pow_two ζ.im]
  have hmod : ‖ζ‖ ≤ H := by
    refine (le_div_iff₀ hζ).2 ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm ζ) (norm_nonneg ζ)
  have hsum : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfirst := weighted_loss_gap_form_le gap field D f (‖ζ‖ * x) ζ.re C hζ hgap hout hin
  have hR' : R * ‖ζ‖ * x ^ 2 * (∑ i, f i ^ 2) ≤ R * H * x ^ 2 * (∑ i, f i ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod hR) (sq_nonneg x)) hsum
  rw [← hcoef]
  calc
    _ ≤ (2 * (‖ζ‖ * x) ^ 2 / ζ.re) * C * (∑ i, f i ^ 2) +
          R * H * x ^ 2 * (∑ i, f i ^ 2) := add_le_add hfirst hR'
    _ = _ := by dsimp only [H]; ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatCone

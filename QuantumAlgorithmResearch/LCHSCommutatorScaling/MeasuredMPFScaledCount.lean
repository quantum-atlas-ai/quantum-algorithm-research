module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Absolute weight mass imposed by cancellation of a positive count slope
-/

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFScaledCount

/-- A signed affine rule that cancels slopes in a strictly positive interval
pays at least the ratio of the sum of the endpoints to their difference in
total absolute weight. -/
theorem absMass_ge_of_real_slope_cancel {J : Type*}
    (s : Finset J) (w slope : J → ℝ) (a b : ℝ) (hab : a < b)
    (hwindow : ∀ j ∈ s, a ≤ slope j ∧ slope j ≤ b)
    (hone : (∑ j ∈ s, w j) = 1) (hcancel : (∑ j ∈ s, w j * slope j) = 0) :
    (a + b) / (b - a) ≤ ∑ j ∈ s, |w j| := by
  have hpoint (j : J) (hj : j ∈ s) :
      (a + b) * w j - 2 * (w j * slope j) ≤ (b - a) * |w j| := by
    obtain ⟨hlo, hhi⟩ := hwindow j hj
    have hmid : |a + b - 2 * slope j| ≤ b - a := by
      apply abs_le.mpr
      constructor
      · linarith
      · linarith
    calc
      _ = (a + b - 2 * slope j) * w j := by ring
      _ ≤ |(a + b - 2 * slope j) * w j| := le_abs_self _
      _ = |a + b - 2 * slope j| * |w j| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hmid (abs_nonneg _)
  have hbound : a + b ≤ (b - a) * (∑ j ∈ s, |w j|) := by
    calc
      _ = (a + b) * (∑ j ∈ s, w j) - 2 * (∑ j ∈ s, w j * slope j) := by
        rw [hone, hcancel, mul_one, mul_zero, sub_zero]
      _ = ∑ j ∈ s, ((a + b) * w j - 2 * (w j * slope j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ s, (b - a) * |w j| := Finset.sum_le_sum hpoint
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact (div_le_iff₀ (sub_pos.mpr hab)).2 (by simpa only [mul_comm] using hbound)

/-- Complex phases do not reduce the absolute-mass lower bound imposed by
canceling positive real slopes in a mass-one rule. -/
theorem absMass_ge_of_complex_slope_cancel {J : Type*}
    (s : Finset J) (w : J → ℂ) (slope : J → ℝ) (a b : ℝ) (hab : a < b)
    (hwindow : ∀ j ∈ s, a ≤ slope j ∧ slope j ≤ b)
    (hone : (∑ j ∈ s, w j) = 1)
    (hcancel : (∑ j ∈ s, w j * (slope j : ℂ)) = 0) :
    (a + b) / (b - a) ≤ ∑ j ∈ s, ‖w j‖ := by
  have hrealMass : (∑ j ∈ s, (w j).re) = 1 := by
    simpa only [map_sum, Complex.reCLM_apply, Complex.one_re] using congrArg Complex.reCLM hone
  have hrealCancel : (∑ j ∈ s, (w j).re * slope j) = 0 := by
    simpa only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] using congrArg Complex.reCLM hcancel
  exact (absMass_ge_of_real_slope_cancel s (fun j => (w j).re) slope a b hab
    hwindow hrealMass hrealCancel).trans
    (Finset.sum_le_sum fun j _ => Complex.abs_re_le_norm (w j))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFScaledCount

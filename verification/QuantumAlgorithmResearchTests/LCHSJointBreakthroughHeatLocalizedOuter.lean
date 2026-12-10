module

public import Mathlib.Analysis.Complex.Trigonometric
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatLocalizedOuter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatLocalizedOuter

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

private theorem cosh_le_exp_of_abs_le (x C : ℝ) (hx : |x| ≤ C) : Real.cosh x ≤ Real.exp C := by
  rw [Real.cosh_eq]
  have hp := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have hn := Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)
  linarith only [hp, hn]

/-- The symmetric part of a heat-conjugated flip generator has a
quadratic field bound on the actual loss differences, given the
outgoing loss and incoming degree budgets of the orientation. -/
theorem heat_conjugated_flip_loss_form {E S : Type*} [Fintype E] [Fintype S]
    [DecidableEq S] (src dst : E → S) (D : S → ℝ) (f : S → ℂ)
    (T β N Δ t b ω : ℝ) (hT : 0 < T) (hβ : 0 < β)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hout : ∀ s, ((Finset.univ.filter (fun e => src e = s)).card : ℝ) * T ≤ D s)
    (hin : ∀ s, ((Finset.univ.filter (fun e => dst e = s)).card : ℝ) ≤ N)
    (hstep : ∀ e, |D (src e) - D (dst e)| ≤ 2 * T * Δ) :
    (∑ e, 2 * (T * |ω| * Real.cosh (t * b * (D (src e) - D (dst e)))) *
        ‖f (src e)‖ * ‖f (dst e)‖) - β * (∑ s, D s * ‖f s‖ ^ 2) ≤
      (T * N * (Real.exp (2 * T * Δ * |b|)) ^ 2 * |ω| ^ 2 / β) * ∑ s, ‖f s‖ ^ 2 := by
  let C := 2 * T * Δ * |b|
  have habs (e : E) : |t * b * (D (src e) - D (dst e))| ≤ C := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht₀]
    calc
      t * |b| * |D (src e) - D (dst e)| ≤
          1 * |b| * |D (src e) - D (dst e)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht₁ (abs_nonneg b)) (abs_nonneg _)
      _ ≤ (1 * |b|) * (2 * T * Δ) :=
        mul_le_mul_of_nonneg_left (hstep e) (mul_nonneg zero_le_one (abs_nonneg b))
      _ = C := by dsimp only [C]; ring
  have hw (e : E) :
      T * |ω| * Real.cosh (t * b * (D (src e) - D (dst e))) ≤ T * |ω| * Real.exp C :=
    mul_le_mul_of_nonneg_left (cosh_le_exp_of_abs_le _ _ (habs e))
      (mul_nonneg hT.le (abs_nonneg ω))
  have h := oriented_heat_form_le src dst D (fun s => ‖f s‖)
    (fun e => T * |ω| * Real.cosh (t * b * (D (src e) - D (dst e))))
    T β N (T * |ω| * Real.exp C) hT hβ hout hin hw
  have hnum :
      (T * |ω| * Real.exp C) ^ 2 * N =
        (T * N * (Real.exp C) ^ 2 * |ω| ^ 2) * T := by ring
  have hcoef :
      (T * |ω| * Real.exp C) ^ 2 * N / (β * T) =
        T * N * (Real.exp C) ^ 2 * |ω| ^ 2 / β := by
    rw [hnum, mul_div_mul_right _ _ hT.ne']
  rw [hcoef] at h
  simpa only [abs_of_nonneg (norm_nonneg _), C] using h

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Centering a normalized direction entry
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The orthogonal mixed entry of a normalized rank-one projector differs
from its linear response `b` by at most four times the relative squared
displacement `q`. The other coordinates may contribute to `q` as well. -/
public theorem normalized_mixed_entry_remainder_le
    (a b q : ℝ) (hab : a ^ 2 + b ^ 2 ≤ q) :
    |(1 + a) * b / (1 + 2 * a + q) - b| ≤ 4 * q := by
  let denom : ℝ := 1 + 2 * a + q
  change |(1 + a) * b / denom - b| ≤ 4 * q
  have hq : 0 ≤ q := (add_nonneg (sq_nonneg a) (sq_nonneg b)).trans hab
  have hDen : (1 + a) ^ 2 + b ^ 2 ≤ denom := by
    dsimp [denom]
    nlinarith only [hab]
  have hNonneg : 0 ≤ denom :=
    (add_nonneg (sq_nonneg (1 + a)) (sq_nonneg b)).trans hDen
  by_cases hsmall : q ≤ 1 / 4
  · have ha : |a| ≤ (1 / 2 : ℝ) := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith only [hab, hsmall, sq_nonneg b]
    have hb : |b| ≤ (1 / 2 : ℝ) := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith only [hab, hsmall, sq_nonneg a]
    have hOne : (1 / 2 : ℝ) ≤ 1 + a := by
      linarith only [(abs_le.mp ha).1]
    have hOneSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hOne 2
    have hquarter : (1 / 4 : ℝ) ≤ denom := by
      nlinarith only [hOneSq, hDen, sq_nonneg b]
    have hd : 0 < denom := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hquarter
    have hDiff : (1 + a) * b / denom - b = -(a + q) * b / denom := by
      have hNumerator : (1 + a) * b - b * denom = -(a + q) * b := by
        dsimp [denom]
        ring
      calc
        _ = ((1 + a) * b - b * denom) / denom := by
          rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
        _ = _ := by rw [hNumerator]
    have hAbsSq : |a| ^ 2 + |b| ^ 2 ≤ q := by
      simpa only [sq_abs] using hab
    have hProd : |a| * |b| ≤ q / 2 := by
      nlinarith only [hAbsSq, sq_nonneg (|a| - |b|)]
    have hqb : q * |b| ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left hb hq
    have hNum : |-(a + q) * b| ≤ q := by
      rw [abs_mul, abs_neg]
      calc
        _ ≤ (|a| + q) * |b| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg b)
          simpa only [abs_of_nonneg hq] using abs_add_le a q
        _ ≤ _ := by nlinarith only [hProd, hqb]
    rw [hDiff, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hNum.trans (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hquarter)])
  · have hlarge : (1 / 4 : ℝ) ≤ q := (lt_of_not_ge hsmall).le
    have hb : |b| ≤ 2 * q := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hq)
      have hQuad := mul_nonneg hq (show 0 ≤ 4 * q - 1 by linarith only [hlarge])
      nlinarith only [hab, sq_nonneg a, hQuad]
    have hMixed : |(1 + a) * b / denom| ≤ (1 / 2 : ℝ) := by
      by_cases hzero : denom = 0
      · rw [hzero, div_zero, abs_zero]
        norm_num
      · have hd : 0 < denom := lt_of_le_of_ne hNonneg (Ne.symm hzero)
        rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul]
        have hAbsDen : |1 + a| ^ 2 + |b| ^ 2 ≤ denom := by
          simpa only [sq_abs] using hDen
        nlinarith only [hAbsDen, sq_nonneg (|1 + a| - |b|)]
    calc
      _ ≤ |(1 + a) * b / denom| + |b| := abs_sub _ _
      _ ≤ 1 / 2 + 2 * q := add_le_add hMixed hb
      _ ≤ _ := by linarith only [hlarge]

end QuantumAlgorithmResearch.NsdeWiener

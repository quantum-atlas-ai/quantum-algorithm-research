module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Precision of the positive-root tangent amplitudes
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The two fixed-phase coefficients of the positive root of a normalized
tangent covariance are square-error stable in the variance. The bound
includes zero variance and does not require a positive spectral gap. -/
public theorem tangent_root_amplitude_error_sq_le
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / Real.sqrt (1 + a) - 1 / Real.sqrt (1 + b)) ^ 2 +
      (Real.sqrt a / Real.sqrt (1 + a) - Real.sqrt b / Real.sqrt (1 + b)) ^ 2 ≤
      |a - b| := by
  let t := Real.sqrt a
  let u := Real.sqrt b
  let r := Real.sqrt (1 + a)
  let s := Real.sqrt (1 + b)
  have hr : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right ha : 1 ≤ 1 + a)
  have hs : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right hb : 1 ≤ 1 + b)
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hsPos : 0 < s := zero_lt_one.trans_le hs
  have hScale : 1 ≤ r * s := by
    simpa only [one_mul] using mul_le_mul hr hs zero_le_one hrPos.le
  have htSq : t ^ 2 = a := Real.sq_sqrt ha
  have huSq : u ^ 2 = b := Real.sq_sqrt hb
  have hrSq : r ^ 2 = 1 + t ^ 2 := by
    rw [htSq]
    exact Real.sq_sqrt (add_nonneg zero_le_one ha)
  have hsSq : s ^ 2 = 1 + u ^ 2 := by
    rw [huSq]
    exact Real.sq_sqrt (add_nonneg zero_le_one hb)
  have hUnit (v n : ℝ) (hn : 0 < n) (hnSq : n ^ 2 = 1 + v ^ 2) :
      (1 / n) ^ 2 + (v / n) ^ 2 = 1 := by
    calc
      _ = (1 + v ^ 2) / n ^ 2 := by rw [div_pow, div_pow, one_pow, add_div]
      _ = _ := by rw [← hnSq, div_self (pow_ne_zero 2 hn.ne')]
  have hDot : (r * s) * (1 / r * (1 / s) + t / r * (u / s)) = 1 + t * u := by
    rw [div_mul_div_comm, div_mul_div_comm, one_mul, ← add_div]
    exact mul_div_cancel₀ _ (mul_ne_zero hrPos.ne' hsPos.ne')
  have hGap :
      (r * s) * ((1 / r - 1 / s) ^ 2 + (t / r - u / s) ^ 2) =
        (t - u) ^ 2 - (r - s) ^ 2 := by
    calc
      _ = (r * s) * (((1 / r) ^ 2 + (t / r) ^ 2) + ((1 / s) ^ 2 + (u / s) ^ 2)) -
          2 * ((r * s) * (1 / r * (1 / s) + t / r * (u / s))) := by ring
      _ = 2 * (r * s) - 2 * (1 + t * u) := by
        rw [hUnit t r hrPos hrSq, hUnit u s hsPos hsSq, hDot]
        ring
      _ = _ := by nlinarith only [hrSq, hsSq]
  have hSqrtGap : (t - u) ^ 2 ≤ |a - b| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      have hProd := mul_nonneg (Real.sqrt_nonneg a)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
      change 0 ≤ t * (u - t) at hProd
      nlinarith only [htSq, huSq, hProd]
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      have hProd := mul_nonneg (Real.sqrt_nonneg b)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
      change 0 ≤ u * (t - u) at hProd
      nlinarith only [htSq, huSq, hProd]
  change (1 / r - 1 / s) ^ 2 + (t / r - u / s) ^ 2 ≤ |a - b|
  calc
    _ = 1 * ((1 / r - 1 / s) ^ 2 + (t / r - u / s) ^ 2) := (one_mul _).symm
    _ ≤ (r * s) * ((1 / r - 1 / s) ^ 2 + (t / r - u / s) ^ 2) :=
      mul_le_mul_of_nonneg_right hScale (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (t - u) ^ 2 - (r - s) ^ 2 := hGap
    _ ≤ (t - u) ^ 2 := sub_le_self _ (sq_nonneg _)
    _ ≤ _ := hSqrtGap

end QuantumAlgorithmResearch.NsdeWiener

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! # The actual Poisson phase-gap parameter

The maximum below supplies the separation and sample-size requirements together.
Its admissibility uses the stated small-precision and large-sample domain; the
inverse-square identity only needs positive sample size, scale and precision.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- Choose the larger of the precision gap and the finite-sample gap. -/
noncomputable def poissonGapParameter (n : ℕ) (k epsilon : ℝ) : ℝ :=
  max (2 * epsilon / k) (Real.sqrt (384 / (n : ℝ)))

/-- The actual maximum satisfies all five Poisson gap requirements in the
small-precision, large-sample domain, with the original constants. -/
theorem poisson_gap_parameter_valid (n : ℕ) (hn : 0 < n)
    (k w epsilon : ℝ) (hk : 0 < k) (hw : 0 < w) (hwk : w < 2 * k)
    (he : 0 < epsilon) (hew : epsilon ≤ w / 5)
    (hnlarge : 2400 * k ^ 2 / w ^ 2 ≤ (n : ℝ)) :
    0 < poissonGapParameter n k epsilon ∧
      poissonGapParameter n k epsilon ≤ 1 ∧
      2 * epsilon ≤ k * poissonGapParameter n k epsilon ∧
      5 * (k * poissonGapParameter n k epsilon) ≤ 2 * w ∧
      384 ≤ (n : ℝ) * (poissonGapParameter n k epsilon) ^ 2 := by
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprecision : 0 < 2 * epsilon / k := by positivity
  have hleft : 2 * epsilon / k ≤ poissonGapParameter n k epsilon :=
    le_max_left _ _
  have hright : Real.sqrt (384 / (n : ℝ)) ≤ poissonGapParameter n k epsilon :=
    le_max_right _ _
  have hpositive : 0 < poissonGapParameter n k epsilon :=
    hprecision.trans_le hleft
  have hsize : 2400 * k ^ 2 ≤ (n : ℝ) * w ^ 2 :=
    (div_le_iff₀ (pow_pos hw 2)).mp hnlarge
  have hprecisionWidth : 2 * epsilon / k ≤ 2 * w / (5 * k) := by
    apply (div_le_div_iff₀ hk (by positivity : 0 < 5 * k)).mpr
    have hew' : 10 * epsilon ≤ 2 * w := by linarith only [hew]
    have hscaled := mul_le_mul_of_nonneg_right hew' hk.le
    nlinarith only [hscaled]
  have hsampleWidth : Real.sqrt (384 / (n : ℝ)) ≤ 2 * w / (5 * k) := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * w / (5 * k))).mpr
    have hcross : 384 * (25 * k ^ 2) ≤ (4 * w ^ 2) * (n : ℝ) := by
      nlinarith only [hsize]
    have hratio : 384 / (n : ℝ) ≤ (4 * w ^ 2) / (25 * k ^ 2) :=
      (div_le_div_iff₀ hnreal (by positivity : 0 < 25 * k ^ 2)).mpr hcross
    simpa only [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (5 : ℝ) ^ 2 = 25 by norm_num] using hratio
  have hwidth : poissonGapParameter n k epsilon ≤ 2 * w / (5 * k) :=
    max_le hprecisionWidth hsampleWidth
  have hunit : 2 * w / (5 * k) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 5 * k)).mpr
    linarith only [hwk, hk]
  have hseparation : 2 * epsilon ≤ k * poissonGapParameter n k epsilon :=
    (div_le_iff₀' hk).mp hleft
  have hwidthProduct : 5 * (k * poissonGapParameter n k epsilon) ≤ 2 * w := by
    have h := (le_div_iff₀ (by positivity : 0 < 5 * k)).mp hwidth
    nlinarith only [h]
  have hsquare : 384 / (n : ℝ) ≤ (poissonGapParameter n k epsilon) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg (384 / (n : ℝ))) hpositive.le).mpr hright
    rwa [Real.sq_sqrt (by positivity : 0 ≤ 384 / (n : ℝ))] at h
  exact ⟨hpositive, hwidth.trans hunit, hseparation, hwidthProduct,
    (div_le_iff₀' hnreal).mp hsquare⟩

/-- The inverse-square cost of the actual maximum is exactly the smaller of
the precision and finite-sample costs. This identity does not assert the
five admissibility requirements outside their parameter domain. -/
theorem poisson_gap_parameter_inverse (n : ℕ) (hn : 0 < n)
    (k epsilon : ℝ) (hk : 0 < k) (he : 0 < epsilon) :
    1 / (poissonGapParameter n k epsilon) ^ 2 =
      min (k ^ 2 / (4 * epsilon ^ 2)) ((n : ℝ) / 384) := by
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprecision : 0 < 2 * epsilon / k := by positivity
  have hsample : 0 < Real.sqrt (384 / (n : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hprecisionInverse : 1 / (2 * epsilon / k) ^ 2 = k ^ 2 / (4 * epsilon ^ 2) := by
    norm_num [div_pow, mul_pow, one_div_div]
  have hsampleInverse : 1 / (Real.sqrt (384 / (n : ℝ))) ^ 2 = (n : ℝ) / 384 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 384 / (n : ℝ)), one_div_div]
  by_cases h : Real.sqrt (384 / (n : ℝ)) ≤ 2 * epsilon / k
  · have hsquare := (sq_le_sq₀ hsample.le hprecision.le).mpr h
    have hinverse := one_div_le_one_div_of_le (pow_pos hsample 2) hsquare
    rw [hprecisionInverse, hsampleInverse] at hinverse
    rw [poissonGapParameter, max_eq_left h, hprecisionInverse, min_eq_left hinverse]
  · have h' : 2 * epsilon / k ≤ Real.sqrt (384 / (n : ℝ)) :=
      (lt_of_not_ge h).le
    have hsquare := (sq_le_sq₀ hprecision.le hsample.le).mpr h'
    have hinverse := one_div_le_one_div_of_le (pow_pos hprecision 2) hsquare
    rw [hprecisionInverse, hsampleInverse] at hinverse
    rw [poissonGapParameter, max_eq_right h', hsampleInverse, min_eq_right hinverse]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

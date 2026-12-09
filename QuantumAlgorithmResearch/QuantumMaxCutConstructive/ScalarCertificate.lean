import QuantumAlgorithmResearch.QuantumMaxCutConstructive.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Rational scalar certificates for the constructive Quantum Max-Cut program

These theorems concern the exact rational expressions in `Model`. The Gaussian,
matching, state-construction, and finite-precision bridges are separate duties.
-/

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

private def gapCurvature : ℝ := 2227456 / 5546875

/-- Formal derivative of the degree-eight certificate polynomial. -/
private def gapSlope (a x : ℝ) : ℝ :=
  1137 / 1250 + 9228032 / 16640625 - 3 * a +
    2 * (2227456 / 5546875) * x +
    3 * (4614016 / 83203125) * x ^ 2 +
    4 * (1113728 / 27734375) * x ^ 3 +
    5 * (3460512 / 194140625) * x ^ 4 +
    6 * (357984 / 27734375) * x ^ 5 +
    7 * (576752 / 69890625) * x ^ 6 +
    8 * (19888 / 3328125) * x ^ 7

/-- Positive quotient of the remainder after retaining the quadratic term. -/
private def gapRemainder (x v : ℝ) : ℝ :=
  (4614016 / 83203125) * (x + 2 * v) +
    (1113728 / 27734375) * (x ^ 2 + 2 * v * x + 3 * v ^ 2) +
    (3460512 / 194140625) *
      (x ^ 3 + 2 * v * x ^ 2 + 3 * v ^ 2 * x + 4 * v ^ 3) +
    (357984 / 27734375) *
      (x ^ 4 + 2 * v * x ^ 3 + 3 * v ^ 2 * x ^ 2 +
        4 * v ^ 3 * x + 5 * v ^ 4) +
    (576752 / 69890625) *
      (x ^ 5 + 2 * v * x ^ 4 + 3 * v ^ 2 * x ^ 3 +
        4 * v ^ 3 * x ^ 2 + 5 * v ^ 4 * x + 6 * v ^ 5) +
    (19888 / 3328125) *
      (x ^ 6 + 2 * v * x ^ 5 + 3 * v ^ 2 * x ^ 4 +
        4 * v ^ 3 * x ^ 3 + 5 * v ^ 4 * x ^ 2 +
        6 * v ^ 5 * x + 7 * v ^ 6)

private theorem gap_tangent_square (a x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    certificateGap a v + gapSlope a v * (x - v) +
      gapCurvature * (x - v) ^ 2 ≤ certificateGap a x := by
  have hrem : 0 ≤ gapRemainder x v := by
    unfold gapRemainder
    positivity
  have hid :
      certificateGap a x -
          (certificateGap a v + gapSlope a v * (x - v) +
            gapCurvature * (x - v) ^ 2) =
        (x - v) ^ 2 * gapRemainder x v := by
    unfold certificateGap correlationLower gapSlope gapCurvature gapRemainder
    ring
  have hn : 0 ≤
      certificateGap a x -
        (certificateGap a v + gapSlope a v * (x - v) +
          gapCurvature * (x - v) ^ 2) := by
    rw [hid]
    exact mul_nonneg (sq_nonneg (x - v)) hrem
  linarith only [hn]

/-- The tail gain covers the global minimum of the rational polynomial bound. -/
theorem certificateGap_inner (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ certificateGap (targetRatio - localGain) x := by
  have hb := gap_tangent_square (targetRatio - localGain) x (5 / 12) hx
    (by norm_num : (0 : ℝ) ≤ 5 / 12)
  have hvalue :
      certificateGap (targetRatio - localGain) (5 / 12) =
        (50447625515087 : ℝ) / 24451431923520000000 := by
    norm_num [certificateGap, correlationLower, targetRatio, localGain]
  have hslope :
      gapSlope (targetRatio - localGain) (5 / 12) =
        (18319796262881 : ℝ) / 33960322116000000 := by
    norm_num [gapSlope, targetRatio, localGain]
  rw [hvalue, hslope] at hb
  norm_num [gapCurvature] at hb
  have hsq := sq_nonneg
    (2 * ((2227456 : ℝ) / 5546875) * (x - 5 / 12) +
      (18319796262881 : ℝ) / 33960322116000000)
  nlinarith only [hb, hsq]

/-- To the left of the tail interval, the baseline polynomial already suffices. -/
theorem certificateGap_left (x : ℝ) (hx : 0 ≤ x) (hleft : x ≤ 19 / 50) :
    0 ≤ certificateGap targetRatio x := by
  have hb := gap_tangent_square targetRatio x (19 / 50) hx
    (by norm_num : (0 : ℝ) ≤ 19 / 50)
  have hvalue : 0 ≤ certificateGap targetRatio (19 / 50) := by
    norm_num [certificateGap, correlationLower, targetRatio]
  have hslope : gapSlope targetRatio (19 / 50) ≤ 0 := by
    norm_num [gapSlope, targetRatio]
  have hlinear : 0 ≤ gapSlope targetRatio (19 / 50) * (x - 19 / 50) :=
    mul_nonneg_of_nonpos_of_nonpos hslope (sub_nonpos.mpr hleft)
  have hquadratic : 0 ≤ gapCurvature * (x - 19 / 50) ^ 2 :=
    mul_nonneg (by norm_num [gapCurvature]) (sq_nonneg (x - 19 / 50))
  linarith only [hb, hvalue, hlinear, hquadratic]

/-- To the right of the tail interval, the baseline polynomial already suffices. -/
theorem certificateGap_right (x : ℝ) (hright : 23 / 50 ≤ x) :
    0 ≤ certificateGap targetRatio x := by
  have hx : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 23 / 50) hright
  have hb := gap_tangent_square targetRatio x (23 / 50) hx
    (by norm_num : (0 : ℝ) ≤ 23 / 50)
  have hvalue : 0 ≤ certificateGap targetRatio (23 / 50) := by
    norm_num [certificateGap, correlationLower, targetRatio]
  have hslope : 0 ≤ gapSlope targetRatio (23 / 50) := by
    norm_num [gapSlope, targetRatio]
  have hlinear : 0 ≤ gapSlope targetRatio (23 / 50) * (x - 23 / 50) :=
    mul_nonneg hslope (sub_nonneg.mpr hright)
  have hquadratic : 0 ≤ gapCurvature * (x - 23 / 50) ^ 2 :=
    mul_nonneg (by norm_num [gapCurvature]) (sq_nonneg (x - 23 / 50))
  linarith only [hb, hvalue, hlinear, hquadratic]

/-! The following independent certificate retains the rational dependence of
the tail gain on the correlation. It does not change the three goals above. -/

private def idealNumerator (x : ℝ) : ℝ :=
  (1 + x) * certificateGap (7679 / 12500) x +
    (11319 / 10000000) * (3 * x - 1) * (1 - x)

private def idealCurvature : ℝ := 41241559 / 2130000000

private def idealSlope (x : ℝ) : ℝ :=
  -(155385629 / 532500000) +
    2 * (41241559 / 2130000000) * x +
    3 * (38025856 / 83203125) * x ^ 2 +
    4 * (318208 / 3328125) * x ^ 3 +
    5 * (11256608 / 194140625) * x ^ 4 +
    6 * (238656 / 7765625) * x ^ 5 +
    7 * (36971792 / 1747265625) * x ^ 6 +
    8 * (39776 / 2795625) * x ^ 7 +
    9 * (19888 / 3328125) * x ^ 8

private def idealRemainder (x v : ℝ) : ℝ :=
  (38025856 / 83203125) * (x + 2 * v) +
    (318208 / 3328125) * (x ^ 2 + 2 * v * x + 3 * v ^ 2) +
    (11256608 / 194140625) *
      (x ^ 3 + 2 * v * x ^ 2 + 3 * v ^ 2 * x + 4 * v ^ 3) +
    (238656 / 7765625) *
      (x ^ 4 + 2 * v * x ^ 3 + 3 * v ^ 2 * x ^ 2 +
        4 * v ^ 3 * x + 5 * v ^ 4) +
    (36971792 / 1747265625) *
      (x ^ 5 + 2 * v * x ^ 4 + 3 * v ^ 2 * x ^ 3 +
        4 * v ^ 3 * x ^ 2 + 5 * v ^ 4 * x + 6 * v ^ 5) +
    (39776 / 2795625) *
      (x ^ 6 + 2 * v * x ^ 5 + 3 * v ^ 2 * x ^ 4 +
        4 * v ^ 3 * x ^ 3 + 5 * v ^ 4 * x ^ 2 +
        6 * v ^ 5 * x + 7 * v ^ 6) +
    (19888 / 3328125) *
      (x ^ 7 + 2 * v * x ^ 6 + 3 * v ^ 2 * x ^ 5 +
        4 * v ^ 3 * x ^ 4 + 5 * v ^ 4 * x ^ 3 +
        6 * v ^ 5 * x ^ 2 + 7 * v ^ 6 * x + 8 * v ^ 7)

private theorem ideal_tangent_square (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    idealNumerator v + idealSlope v * (x - v) +
      idealCurvature * (x - v) ^ 2 ≤ idealNumerator x := by
  have hrem : 0 ≤ idealRemainder x v := by
    unfold idealRemainder
    positivity
  have hid :
      idealNumerator x -
          (idealNumerator v + idealSlope v * (x - v) +
            idealCurvature * (x - v) ^ 2) =
        (x - v) ^ 2 * idealRemainder x v := by
    unfold idealNumerator certificateGap correlationLower idealSlope
      idealCurvature idealRemainder
    ring
  have hn : 0 ≤
      idealNumerator x -
        (idealNumerator v + idealSlope v * (x - v) +
          idealCurvature * (x - v) ^ 2) := by
    rw [hid]
    exact mul_nonneg (sq_nonneg (x - v)) hrem
  linarith only [hn]

/-- The rational polynomial including the variable tail gain certifies 0.61432. -/
theorem idealNumerator_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (1 + x) * certificateGap (7679 / 12500 : ℝ) x +
      (11319 / 10000000 : ℝ) * (3 * x - 1) * (1 - x) := by
  change 0 ≤ idealNumerator x
  have hb := ideal_tangent_square x (83 / 200) hx
    (by norm_num : (0 : ℝ) ≤ 83 / 200)
  have hvalue :
      idealNumerator (83 / 200) =
        (4932946183974502703987 : ℝ) / 319500000000000000000000000 := by
    norm_num [idealNumerator, certificateGap, correlationLower]
  have hslope :
      idealSlope (83 / 200) =
        (-1309456138444667187131 : ℝ) / 3727500000000000000000000 := by
    norm_num [idealSlope]
  rw [hvalue, hslope] at hb
  norm_num [idealCurvature] at hb
  have hsq := sq_nonneg
    (2 * ((41241559 : ℝ) / 2130000000) * (x - 83 / 200) +
      (-1309456138444667187131 : ℝ) / 3727500000000000000000000)
  nlinarith only [hb, hsq]

/-- The original baseline covers the left exterior for the ideal 0.61432 ratio. -/
theorem idealCertificateGap_left (x : ℝ) (hx : 0 ≤ x)
    (hleft : x ≤ 19 / 50) :
    0 ≤ certificateGap (7679 / 12500 : ℝ) x := by
  have hb := gap_tangent_square (7679 / 12500) x (19 / 50) hx
    (by norm_num : (0 : ℝ) ≤ 19 / 50)
  have hvalue : 0 ≤ certificateGap (7679 / 12500 : ℝ) (19 / 50) := by
    norm_num [certificateGap, correlationLower]
  have hslope : gapSlope (7679 / 12500) (19 / 50) ≤ 0 := by
    norm_num [gapSlope]
  have hlinear : 0 ≤ gapSlope (7679 / 12500) (19 / 50) * (x - 19 / 50) :=
    mul_nonneg_of_nonpos_of_nonpos hslope (sub_nonpos.mpr hleft)
  have hquadratic : 0 ≤ gapCurvature * (x - 19 / 50) ^ 2 :=
    mul_nonneg (by norm_num [gapCurvature]) (sq_nonneg (x - 19 / 50))
  linarith only [hb, hvalue, hlinear, hquadratic]

/-- The original baseline covers the right exterior for the ideal 0.61432 ratio. -/
theorem idealCertificateGap_right (x : ℝ) (hright : 23 / 50 ≤ x) :
    0 ≤ certificateGap (7679 / 12500 : ℝ) x := by
  have hx : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 23 / 50) hright
  have hb := gap_tangent_square (7679 / 12500) x (23 / 50) hx
    (by norm_num : (0 : ℝ) ≤ 23 / 50)
  have hvalue : 0 ≤ certificateGap (7679 / 12500 : ℝ) (23 / 50) := by
    norm_num [certificateGap, correlationLower]
  have hslope : 0 ≤ gapSlope (7679 / 12500) (23 / 50) := by
    norm_num [gapSlope]
  have hlinear : 0 ≤ gapSlope (7679 / 12500) (23 / 50) * (x - 23 / 50) :=
    mul_nonneg hslope (sub_nonneg.mpr hright)
  have hquadratic : 0 ≤ gapCurvature * (x - 23 / 50) ^ 2 :=
    mul_nonneg (by norm_num [gapCurvature]) (sq_nonneg (x - 23 / 50))
  linarith only [hb, hvalue, hlinear, hquadratic]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive

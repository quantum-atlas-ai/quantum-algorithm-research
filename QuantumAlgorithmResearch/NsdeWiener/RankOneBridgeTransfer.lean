module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Two separated response bands for one scalar bridge input
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The Gram form of two planar response columns controls the squared
determinant times the squared norm of every test direction. -/
public theorem two_response_columns_gram_bound (a b c d x y : ℝ) :
    (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((a * x + b * y) ^ 2 + (c * x + d * y) ^ 2) := by
  let p := a * x + b * y
  let q := c * x + d * y
  change _ ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2)
  have hIdentity :
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2) -
          (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) =
        (b * p + d * q) ^ 2 + (a * p + c * q) ^ 2 := by
    dsimp only [p, q]
    ring
  apply sub_nonneg.mp
  rw [hIdentity]
  exact add_nonneg (sq_nonneg (b * p + d * q)) (sq_nonneg (a * p + c * q))

/-- The averages from the first and last quarters of the lag window
supply two responses with a quantitative lower Gram bound. The input
coordinates are in units of the transfer amplitude and slope. -/
public theorem separated_response_bands_gram_bound
    (r a b c d x y : ℝ)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (ha₀ : 9 / 10 ≤ a) (ha₁ : a ≤ 11 / 10)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 11 / 40 * r)
    (hc₀ : 9 / 10 ≤ c) (hc₁ : c ≤ 11 / 10)
    (hd₀ : 27 / 40 * r ≤ d) (hd₁ : d ≤ 11 / 10 * r) :
    (9 / 500) * r ^ 2 * (x ^ 2 + y ^ 2) ≤
      (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2 := by
  have ha : 0 ≤ a := by linarith only [ha₀]
  have hc : 0 ≤ c := by linarith only [hc₀]
  have hd : 0 ≤ d := (mul_nonneg (by norm_num) hr).trans hd₀
  have hprodLow : (9 / 10 : ℝ) * (27 / 40 * r) ≤ a * d :=
    mul_le_mul ha₀ hd₀ (mul_nonneg (by norm_num) hr) ha
  have hprodUp : b * c ≤ (11 / 40 * r) * (11 / 10) :=
    mul_le_mul hb₁ hc₁ hc (mul_nonneg (by norm_num) hr)
  have hdet : (3 / 10 : ℝ) * r ≤ a * d - b * c := by
    linarith only [hprodLow, hprodUp, hr]
  have hdetSquare := pow_le_pow_left₀
    (mul_nonneg (by norm_num : 0 ≤ (3 / 10 : ℝ)) hr) hdet 2
  have hb : b ≤ 11 / 10 := by linarith only [hb₁, hr₁]
  have hd' : d ≤ 11 / 10 := by linarith only [hd₁, hr₁]
  have hTrace : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 5 := by
    nlinarith only [pow_le_pow_left₀ ha ha₁ 2, pow_le_pow_left₀ hb₀ hb 2,
      pow_le_pow_left₀ hc hc₁ 2, pow_le_pow_left₀ hd hd' 2]
  have hNorm : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  let energy := (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2
  have hEnergy : 0 ≤ energy :=
    add_nonneg (sq_nonneg (a * x + b * y)) (sq_nonneg (c * x + d * y))
  change _ ≤ energy
  calc
    _ = ((3 / 10 * r) ^ 2 * (x ^ 2 + y ^ 2)) / 5 := by ring
    _ ≤ ((a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2)) / 5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdetSquare hNorm) (by norm_num)
    _ ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * energy / 5 :=
      div_le_div_of_nonneg_right (two_response_columns_gram_bound a b c d x y) (by norm_num)
    _ ≤ 5 * energy / 5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTrace hEnergy) (by norm_num)
    _ = _ := by ring

/-- The normalized bridge area regression weight on a cell. Multiplying
the area observation by the weighted average recovers its regression
contribution to a scalar linear bridge integral. -/
@[expose] public noncomputable def bridgeAreaRegressionWeight (h s : ℝ) : ℝ :=
  6 * s * (h - s) / h ^ 3

/-- The response coefficient obtained by area regression on one cell. -/
@[expose] public noncomputable def bridgeAreaResponseAverage (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in 0..h, bridgeAreaRegressionWeight h s * f s

/-- The polynomial area regression weight has unit mass on its cell. -/
public theorem bridge_area_regression_weight_integral (h : ℝ) (hh : 0 < h) :
    (∫ s in 0..h, bridgeAreaRegressionWeight h s) = 1 := by
  have h₁ : (∫ s in 0..h, s) = h ^ 2 / 2 := by norm_num [integral_id]
  have h₂ : (∫ s in 0..h, s ^ 2) = h ^ 3 / 3 := by norm_num [integral_pow]
  have hLinear : IntervalIntegrable (fun s : ℝ => h * s) MeasureTheory.volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hSquare : IntervalIntegrable (fun s : ℝ => s ^ 2) MeasureTheory.volume 0 h :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hPoly : (∫ s in 0..h, h * s - s ^ 2) = h ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub hLinear hSquare, intervalIntegral.integral_const_mul, h₁, h₂]
    ring
  calc
    _ = (6 / h ^ 3) * (∫ s in 0..h, h * s - s ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      unfold bridgeAreaRegressionWeight
      ring
    _ = h ^ 3 / h ^ 3 := by rw [hPoly]; ring
    _ = _ := div_self (pow_ne_zero _ hh.ne')

/-- A continuous response in a cell retains its pointwise bounds after
regression on the bridge area. -/
public theorem bridge_area_response_average_bounds
    (h lo hi : ℝ) (f : ℝ → ℝ) (hh : 0 < h) (hf : Continuous f)
    (hBounds : ∀ s ∈ Set.Icc 0 h, lo ≤ f s ∧ f s ≤ hi) :
    lo ≤ bridgeAreaResponseAverage h f ∧ bridgeAreaResponseAverage h f ≤ hi := by
  have hWeight : Continuous (bridgeAreaRegressionWeight h) :=
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).div_const _
  have hWeightNonneg (s : ℝ) (hs : s ∈ Set.Icc 0 h) :
      0 ≤ bridgeAreaRegressionWeight h s := by
    unfold bridgeAreaRegressionWeight
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2))
      (pow_nonneg hh.le 3)
  have hConst (v : ℝ) :
      (∫ s in 0..h, bridgeAreaRegressionWeight h s * v) = v := by
    rw [intervalIntegral.integral_mul_const, bridge_area_regression_weight_integral h hh, one_mul]
  unfold bridgeAreaResponseAverage
  constructor
  · rw [← hConst lo]
    exact intervalIntegral.integral_mono_on hh.le
      ((hWeight.mul continuous_const).intervalIntegrable _ _)
      ((hWeight.mul hf).intervalIntegrable _ _)
      (fun s hs => mul_le_mul_of_nonneg_left (hBounds s hs).1 (hWeightNonneg s hs))
  · rw [← hConst hi]
    exact intervalIntegral.integral_mono_on hh.le
      ((hWeight.mul hf).intervalIntegrable _ _)
      ((hWeight.mul continuous_const).intervalIntegrable _ _)
      (fun s hs => mul_le_mul_of_nonneg_left (hBounds s hs).2 (hWeightNonneg s hs))

end QuantumAlgorithmResearch.NsdeWiener

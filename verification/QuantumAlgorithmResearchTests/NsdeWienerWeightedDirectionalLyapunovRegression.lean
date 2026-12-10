module

public import QuantumAlgorithmResearch.NsdeWiener.WeightedDirectionalLyapunov

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict consumers for the weighted high-noise family
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerWeightedDirectionalLyapunovRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

/-- The weighted three-coordinate drift keeps the margin for both
covariance choices. The fast coordinate couples to one unit vector in
the active plane, which contains the entire quadratic output. -/
theorem weighted_high_noise_feedback_margin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p cP k0 x : ℝ) (e q y : E) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hTrace : cP ≤ 33 / 32) (hActive : 127 / 128 ≤ k0)
    (he : ‖e‖ = 1) (hq : ‖q‖ ≤ 1) :
    cP / 2 - ((1 - p / 2) * x ^ 2 - (1 - p) * x * ⟪e, y⟫_ℝ + k0 * ‖y‖ ^ 2) +
      (-1 - ⟪y, q⟫_ℝ + 1 / 16) ≤ 0 := by
  have hFast : 0 < 1 - p / 2 := by linarith only [hp1]
  have hCrossNonneg : 0 ≤ (1 - p) / 2 := by linarith only [hp1]
  have hCross : ‖((1 - p) / 2) • e‖ ^ 2 / (1 - p / 2) ≤ 1 / 4 := by
    apply (div_le_iff₀ hFast).mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCrossNonneg, he, mul_one]
    have hProd := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    nlinarith only [hProd, hp0]
  have hSchur : (95 / 128 : ℝ) + ‖((1 - p) / 2) • e‖ ^ 2 / (1 - p / 2) ≤ k0 := by
    linarith only [hCross, hActive]
  have hDrive : ‖q‖ ^ 2 ≤ (-4 * ((33 / 64 : ℝ) - 1 + 1 / 16)) * (95 / 128) := by
    exact (pow_le_pow_left₀ (norm_nonneg q) hq 2).trans (by norm_num)
  have hMargin := scalar_block_directional_margin (1 - p / 2) k0 (95 / 128)
    ((33 / 64 : ℝ) - 1 + 1 / 16) x (((1 - p) / 2) • e) q y hFast
    (by norm_num) hSchur hDrive
  rw [real_inner_smul_left] at hMargin
  nlinarith only [hMargin, hTrace]

/-- For the same family, either unweighted covariance has trace at
least the square of the strong noise scale. A unit quadratic output in
the third direction violates every allowed radial margin. -/
theorem high_noise_unweighted_radial_obstruction
    (amplitude c theta variance gamma : ℝ)
    (hAmplitude : 2 ≤ amplitude) (hTrace : amplitude ^ 2 ≤ c)
    (hTheta : 0 < theta) (hThetaUpper : theta < 1)
    (hVariance : 0 ≤ variance) (hVarianceUpper : variance ≤ 1 / 64)
    (hGamma : 0 ≤ gamma) :
    8 * theta * (1 - theta * variance) * (1 - theta * c - gamma) < 1 := by
  have hc : 2 < c := by
    nlinarith only [hAmplitude, hTrace, sq_nonneg (amplitude - 2)]
  have hProd : theta * variance ≤ (1 / 64 : ℝ) := by
    calc
      _ ≤ 1 * variance := mul_le_mul_of_nonneg_right hThetaUpper.le hVariance
      _ = variance := one_mul _
      _ ≤ 1 / 64 := hVarianceUpper
  have hCorrection : 0 ≤ 1 - theta * variance := by linarith only [hProd]
  exact radial_trace_direction_budget_lt_one c theta (1 - theta * variance) gamma
    hc hTheta.le hCorrection (sub_le_self _ (mul_nonneg hTheta.le hVariance)) hGamma

end QuantumAlgorithmResearchTests.NsdeWienerWeightedDirectionalLyapunovRegression

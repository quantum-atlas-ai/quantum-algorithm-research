module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The causal bridge covariance in quadratic feedback
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory

/-- The scalar covariance kernel on a Brownian bridge cell of length `h`. -/
@[expose] public noncomputable def nodalBridgeCovariance (h s u : ℝ) : ℝ :=
  min s u - s * u / h

/-- On the causal triangle, the bridge covariance is the earlier time
multiplied by one minus the normalized later time. -/
public theorem causal_bridge_covariance_apply
    (h s u : ℝ) (hh : 0 < h) (hu : u ≤ s) :
    nodalBridgeCovariance h s u = ((h - s) / h) * u := by
  rw [nodalBridgeCovariance, min_eq_right hu, sub_div, div_self hh.ne']
  ring

/-- A bridge value is correlated with a causal integral only through the
past of its own cell. This is the exact mass of that part of the row. -/
public theorem causal_bridge_covariance_mass (h s : ℝ) (hh : 0 < h) (hs : 0 ≤ s) :
    (∫ u in 0..s, nodalBridgeCovariance h s u) = s ^ 2 * (h - s) / (2 * h) := by
  calc
    _ = ∫ u in 0..s, ((h - s) / h) * u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hs] at hu
      exact causal_bridge_covariance_apply h s u hh hu.2
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id, div_mul_eq_div_div]
      ring

/-- A bounded signed response coefficient cannot enlarge the causal bridge
correlation beyond its supremum times the sharp scalar row bound. -/
public theorem causal_bridge_covariance_weighted_abs_le
    (h s M : ℝ) (weight : ℝ → ℝ) (hh : 0 < h) (hs : 0 ≤ s) (hsh : s ≤ h)
    (hM : 0 ≤ M) (hw : ContinuousOn weight (Set.Icc 0 s))
    (hweight : ∀ u ∈ Set.Icc 0 s, |weight u| ≤ M) :
    |∫ u in 0..s, weight u * nodalBridgeCovariance h s u| ≤ M * (2 * h ^ 2 / 27) := by
  have hMin : Continuous (fun u : ℝ => min s u) :=
    continuous_min.comp ((continuous_const : Continuous fun _ : ℝ => s).prodMk continuous_id)
  have hCov : Continuous (nodalBridgeCovariance h s) := by
    unfold nodalBridgeCovariance
    exact hMin.sub ((continuous_const.mul continuous_id).div_const h)
  have hAbs : IntervalIntegrable (fun u => |weight u * nodalBridgeCovariance h s u|)
      volume 0 s :=
    (continuous_abs.comp_continuousOn (hw.mul hCov.continuousOn)).intervalIntegrable_of_Icc hs
  have hUpper : IntervalIntegrable (fun u => M * nodalBridgeCovariance h s u) volume 0 s :=
    (continuous_const.mul hCov).intervalIntegrable _ _
  have hPoly : 27 * s ^ 2 * (h - s) ≤ 4 * h ^ 3 := by
    have hFactor := mul_nonneg (sq_nonneg (3 * s - 2 * h))
      (show 0 ≤ 3 * s + h by linarith only [hs, hh.le])
    nlinarith only [hFactor]
  have hRow : s ^ 2 * (h - s) / (2 * h) ≤ 2 * h ^ 2 / 27 := by
    apply (div_le_iff₀ (show 0 < 2 * h by linarith only [hh])).2
    nlinarith only [hPoly]
  calc
    _ ≤ ∫ u in 0..s, |weight u * nodalBridgeCovariance h s u| :=
      intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ u in 0..s, M * nodalBridgeCovariance h s u := by
      apply intervalIntegral.integral_mono_on hs hAbs hUpper
      intro u hu
      have hNonneg : 0 ≤ nodalBridgeCovariance h s u := by
        rw [causal_bridge_covariance_apply h s u hh hu.2]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hsh) hh.le) hu.1
      rw [abs_mul, abs_of_nonneg hNonneg]
      exact mul_le_mul_of_nonneg_right (hweight u hu) hNonneg
    _ = M * (s ^ 2 * (h - s) / (2 * h)) := by
      rw [intervalIntegral.integral_const_mul, causal_bridge_covariance_mass h s hh hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hRow hM

end QuantumAlgorithmResearch.NsdeWiener

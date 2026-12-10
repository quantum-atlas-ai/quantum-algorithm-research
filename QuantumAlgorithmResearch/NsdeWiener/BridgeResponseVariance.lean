module

public import QuantumAlgorithmResearch.NsdeWiener.NodalBridgeFeedback

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# A covariance floor for a signed linear bridge response
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory

/-- The scalar variance of a bridge integral, written as twice the
causal half of the covariance integral. -/
@[expose] public noncomputable def causalBridgeResponseVariance
    (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  2 * ∫ s in 0..h, f s * ((h - s) / h) * (∫ u in 0..s, u * f u)

/-- The causal response variance agrees with the integral of the actual
Brownian bridge covariance kernel over the causal triangle. -/
public theorem bridge_response_variance_eq_causal_kernel
    (h : ℝ) (f : ℝ → ℝ) (hh : 0 < h) :
    2 * (∫ s in 0..h, ∫ u in 0..s, f s * f u * nodalBridgeCovariance h s u) =
      causalBridgeResponseVariance h f := by
  unfold causalBridgeResponseVariance
  apply congrArg (fun z : ℝ => 2 * z)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hh.le] at hs
  calc
    _ = ∫ u in 0..s, (f s * ((h - s) / h)) * (u * f u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      change f s * f u * nodalBridgeCovariance h s u =
        (f s * ((h - s) / h)) * (u * f u)
      calc
        _ = (f s * f u) * (((h - s) / h) * u) :=
          congrArg (fun k : ℝ => (f s * f u) * k)
            (causal_bridge_covariance_apply h s u hh hu.2)
        _ = _ := by ring
    _ = _ := intervalIntegral.integral_const_mul (f s * ((h - s) / h))
      (fun u => u * f u)

/-- A constant cell response has bridge variance equal to the squared
coefficient times the cube of the cell width divided by twelve. -/
public theorem constant_bridge_response_variance (h g : ℝ) (hh : 0 < h) :
    causalBridgeResponseVariance h (fun _ => g) = g ^ 2 * h ^ 3 / 12 := by
  have hInner (s : ℝ) : (∫ u in 0..s, u * g) = g * s ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have h2 : (∫ s in 0..h, s ^ 2) = h ^ 3 / 3 := by
    norm_num [integral_pow]
  have h3 : (∫ s in 0..h, s ^ 3) = h ^ 4 / 4 := by
    norm_num [integral_pow]
  have hPoly : (∫ s in 0..h, h * s ^ 2 - s ^ 3) = h ^ 4 / 12 := by
    have hi2 : IntervalIntegrable (fun s : ℝ => h * s ^ 2) volume 0 h :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun s : ℝ => s ^ 3) volume 0 h :=
      (continuous_id.pow 3).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi2 hi3, intervalIntegral.integral_const_mul, h2, h3]
    ring
  have hPull :
      (∫ s in 0..h, g * ((h - s) / h) * (g * s ^ 2 / 2)) =
        (g ^ 2 / (2 * h)) * (∫ s in 0..h, h * s ^ 2 - s ^ 3) := by
    calc
      _ = ∫ s in 0..h, (g ^ 2 / (2 * h)) * (h * s ^ 2 - s ^ 3) := by
        apply intervalIntegral.integral_congr
        intro s _
        change g * ((h - s) / h) * (g * s ^ 2 / 2) =
          (g ^ 2 / (2 * h)) * (h * s ^ 2 - s ^ 3)
        rw [div_mul_eq_div_div]
        ring
      _ = _ := intervalIntegral.integral_const_mul (g ^ 2 / (2 * h))
        (fun s => h * s ^ 2 - s ^ 3)
  unfold causalBridgeResponseVariance
  simp_rw [hInner]
  rw [hPull, hPoly]
  calc
    _ = (h / h) * (g ^ 2 * h ^ 3 / 12) := by
      rw [div_mul_eq_div_div]
      ring
    _ = _ := by rw [div_self hh.ne', one_mul]

/-- A response of one sign whose magnitude stays above `g` contributes
at least `g² h³ / 12` conditional bridge variance on its cell. The input
function is the response after choosing its common sign. -/
public theorem bridge_response_variance_floor
    (h g : ℝ) (f : ℝ → ℝ) (hh : 0 < h) (hg : 0 ≤ g) (hf : Continuous f)
    (hGain : ∀ s ∈ Set.Icc 0 h, g ≤ f s) :
    g ^ 2 * h ^ 3 / 12 ≤ causalBridgeResponseVariance h f := by
  have hIntegrable (v : ℝ → ℝ) (hv : Continuous v) :
      IntervalIntegrable
        (fun s : ℝ => v s * ((h - s) / h) * (∫ u in 0..s, u * v u)) volume 0 h := by
    have hPrimitive : Continuous (fun s : ℝ => ∫ u in 0..s, u * v u) :=
      intervalIntegral.continuous_primitive
        (fun a b => (continuous_id.mul hv).intervalIntegrable a b) 0
    exact ((hv.mul ((continuous_const.sub continuous_id).div_const h)).mul
      hPrimitive).intervalIntegrable _ _
  rw [← constant_bridge_response_variance h g hh]
  unfold causalBridgeResponseVariance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on hh.le
    (hIntegrable (fun _ => g) continuous_const) (hIntegrable f hf)
  intro s hs
  have hCoeff : 0 ≤ (h - s) / h := div_nonneg (sub_nonneg.mpr hs.2) hh.le
  have hIntNonneg : 0 ≤ ∫ u in 0..s, u * g :=
    intervalIntegral.integral_nonneg hs.1 (fun u hu => mul_nonneg hu.1 hg)
  have hIntLe : (∫ u in 0..s, u * g) ≤ ∫ u in 0..s, u * f u := by
    apply intervalIntegral.integral_mono_on hs.1
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      ((continuous_id.mul hf).intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_left (hGain u ⟨hu.1, hu.2.trans hs.2⟩) hu.1
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hGain s hs) hCoeff)
    hIntLe hIntNonneg (mul_nonneg (hg.trans (hGain s hs)) hCoeff)

end QuantumAlgorithmResearch.NsdeWiener

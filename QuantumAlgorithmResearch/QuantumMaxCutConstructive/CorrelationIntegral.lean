import QuantumAlgorithmResearch.QuantumMaxCutConstructive.Model
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# An integral lower bound for the scalar correlation polynomial

This module studies the displayed real interval integral.  It does not assert
that this integral equals the correlation of normalized Gaussian vectors.
That probability-to-integral identity is a separate outstanding bridge.

The imported `Model` contains only the polynomial definition.  The probability-to-integral bridge is a separate obligation.
-/

open MeasureTheory
open scoped Interval

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationIntegral

noncomputable section

def inverseSqrtTaylor (y : ℝ) : ℝ :=
  1 + y / 2 + 3 * y ^ 2 / 8 + 5 * y ^ 3 / 16

def corrKernel (r u : ℝ) : ℝ :=
  (1 - u ^ 2) / Real.sqrt (1 - r ^ 2 * u ^ 2)

def polynomialKernel (r u : ℝ) : ℝ :=
  (1 - u ^ 2) * inverseSqrtTaylor (r ^ 2 * u ^ 2)

def corrIntegral (r : ℝ) : ℝ :=
  (4 * r / Real.pi) * ∫ u in (0 : ℝ)..1, corrKernel r u

/-- A polynomial square certificate, with no analytic approximation hypothesis. -/
theorem inverseSqrtTaylor_residue (y : ℝ) :
    1 - (1 - y) * inverseSqrtTaylor y ^ 2 =
      y ^ 4 * (140 + 56 * y + 35 * y ^ 2 + 25 * y ^ 3) / 256 := by
  unfold inverseSqrtTaylor
  ring

theorem inverseSqrtTaylor_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    inverseSqrtTaylor y ≤ 1 / Real.sqrt (1 - y) := by
  have hrad : 0 < 1 - y := by linarith
  have hroot : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.2 hrad
  have hres : 0 ≤ y ^ 4 * (140 + 56 * y + 35 * y ^ 2 + 25 * y ^ 3) / 256 := by
    positivity
  have hpoly : (1 - y) * inverseSqrtTaylor y ^ 2 ≤ 1 := by
    linarith [inverseSqrtTaylor_residue y]
  have hsq : (inverseSqrtTaylor y * Real.sqrt (1 - y)) ^ 2 ≤ 1 := by
    calc
      (inverseSqrtTaylor y * Real.sqrt (1 - y)) ^ 2 =
          (1 - y) * inverseSqrtTaylor y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hrad)]
        ring
      _ ≤ 1 := hpoly
  have hmul : inverseSqrtTaylor y * Real.sqrt (1 - y) ≤ 1 := by
    nlinarith [sq_nonneg (inverseSqrtTaylor y * Real.sqrt (1 - y) - 1)]
  exact (le_div_iff₀ hroot).2 hmul

theorem square_le_one_of_mem_Icc (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 2 ≤ 1 := by
  have hprod : 0 ≤ (1 - u) * (1 + u) :=
    mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])
  nlinarith

theorem square_lt_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : r ^ 2 < 1 := by
  have hprod : 0 < (1 - r) * (1 + r) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem radicand_pos (r u : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - r ^ 2 * u ^ 2 := by
  have hr2 : r ^ 2 < 1 := square_lt_one r hr0 hr1
  have hu2 : u ^ 2 ≤ 1 := square_le_one_of_mem_Icc u hu
  have hprod : 0 ≤ r ^ 2 * (1 - u ^ 2) :=
    mul_nonneg (sq_nonneg r) (by linarith)
  nlinarith

theorem polynomialKernel_le_corrKernel (r u : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    polynomialKernel r u ≤ corrKernel r u := by
  have hy0 : 0 ≤ r ^ 2 * u ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg u)
  have hy1 : r ^ 2 * u ^ 2 < 1 := by linarith [radicand_pos r u hr0 hr1 hu]
  have hweight : 0 ≤ 1 - u ^ 2 := by linarith [square_le_one_of_mem_Icc u hu]
  have h := mul_le_mul_of_nonneg_left (inverseSqrtTaylor_le _ hy0 hy1) hweight
  simpa only [polynomialKernel, corrKernel, div_eq_mul_inv, one_mul] using h

theorem polynomialKernel_continuous (r : ℝ) : Continuous (polynomialKernel r) := by
  unfold polynomialKernel inverseSqrtTaylor
  fun_prop

theorem corrKernel_continuousOn (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (corrKernel r) (Set.Icc (0 : ℝ) 1) := by
  unfold corrKernel
  apply ContinuousOn.div
  · fun_prop
  · apply ContinuousOn.sqrt
    fun_prop
  · intro u hu
    exact ne_of_gt (Real.sqrt_pos.2 (radicand_pos r u hr0 hr1 hu))

/-- The integrated coefficients are computed exactly, before comparing pi. -/
theorem integral_polynomialKernel (r : ℝ) :
    (∫ u in (0 : ℝ)..1, polynomialKernel r u) =
      (2 / 3 : ℝ) * (1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 5 * r ^ 6 / 336) := by
  have heq : polynomialKernel r = fun u : ℝ =>
      1 + (r ^ 2 / 2 - 1) * u ^ 2 +
        (3 * r ^ 4 / 8 - r ^ 2 / 2) * u ^ 4 +
        (5 * r ^ 6 / 16 - 3 * r ^ 4 / 8) * u ^ 6 -
        (5 * r ^ 6 / 16) * u ^ 8 := by
    funext u
    unfold polynomialKernel inverseSqrtTaylor
    ring
  have h0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u : ℝ => (r ^ 2 / 2 - 1) * u ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have h4 : IntervalIntegrable
      (fun u : ℝ => (3 * r ^ 4 / 8 - r ^ 2 / 2) * u ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 1
  have h6 : IntervalIntegrable
      (fun u : ℝ => (5 * r ^ 6 / 16 - 3 * r ^ 4 / 8) * u ^ 6) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable 0 1
  have h8 : IntervalIntegrable (fun u : ℝ => (5 * r ^ 6 / 16) * u ^ 8) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 8)).intervalIntegrable 0 1
  rw [heq]
  rw [intervalIntegral.integral_sub (((h0.add h2).add h4).add h6) h8,
    intervalIntegral.integral_add ((h0.add h2).add h4) h6,
    intervalIntegral.integral_add (h0.add h2) h4,
    intervalIntegral.integral_add h0 h2]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  ring

theorem integral_polynomialKernel_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ u in (0 : ℝ)..1, polynomialKernel r u) ≤ ∫ u in (0 : ℝ)..1, corrKernel r u := by
  have hp : IntervalIntegrable (polynomialKernel r) volume 0 1 :=
    (polynomialKernel_continuous r).intervalIntegrable 0 1
  have hc : IntervalIntegrable (corrKernel r) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (corrKernel_continuousOn r hr0 hr1)
  exact intervalIntegral.integral_mono_on (by norm_num) hp hc
    (fun u hu => polynomialKernel_le_corrKernel r u hr0 hr1 hu)

theorem pi_lt_355_div_113 : Real.pi < (355 / 113 : ℝ) := by
  exact lt_trans Real.pi_lt_d20 (by norm_num)

theorem rationalCoefficient_le : (904 / 1065 : ℝ) ≤ 8 / (3 * Real.pi) := by
  have hden : 0 < 3 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  apply (le_div_iff₀ hden).2
  nlinarith [pi_lt_355_div_113]

/-- This lower bound concerns `corrIntegral` only.  Identification with the
Gaussian direction correlation is deliberately not part of its conclusion. -/
theorem correlationLower_le_corrIntegral (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    correlationLower r ≤ corrIntegral r := by
  let B : ℝ := 1 + r ^ 2 / 10 + 9 * r ^ 4 / 280 + 5 * r ^ 6 / 336
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hfactor : 0 ≤ r * B := mul_nonneg hr0 hB
  have hscale : 0 ≤ 4 * r / Real.pi :=
    div_nonneg (mul_nonneg (by norm_num) hr0) (le_of_lt Real.pi_pos)
  calc
    correlationLower r = (904 / 1065 : ℝ) * (r * B) := by
      dsimp [correlationLower, B]
      ring
    _ ≤ (8 / (3 * Real.pi)) * (r * B) :=
      mul_le_mul_of_nonneg_right rationalCoefficient_le hfactor
    _ = (4 * r / Real.pi) * (∫ u in (0 : ℝ)..1, polynomialKernel r u) := by
      rw [integral_polynomialKernel]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    _ ≤ corrIntegral r := by
      unfold corrIntegral
      exact mul_le_mul_of_nonneg_left (integral_polynomialKernel_le r hr0 hr1) hscale

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationIntegral

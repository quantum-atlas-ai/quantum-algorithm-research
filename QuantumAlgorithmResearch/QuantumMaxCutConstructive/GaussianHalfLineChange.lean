import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianParameterIntegral
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# The half-line to correlation-kernel change of variable

The primitive is one half of the correlation-kernel interval integral, evaluated
at `sqrt 2 * a / sqrt (1 + 2*a^2)`.  Its derivative is the genuine half-line
kernel and its finite limit is the desired interval integral.  The improper FTC
proves integrability independently of the final integral equality.
-/

open MeasureTheory Filter
open scoped Topology Interval
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianParameterIntegral
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationIntegral

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianHalfLineChange

noncomputable section

def halfLineChange (a : ℝ) : ℝ := Real.sqrt 2 * parameterScale 1 2 a

def halfLineKernel (r a : ℝ) : ℝ :=
  1 / ((1 + 2 * a ^ 2) ^ 2 * Real.sqrt (2 + 4 * (1 - r ^ 2) * a ^ 2))

def halfLinePrimitive (r a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..halfLineChange a, corrKernel r u

theorem change_denominator_pos (a : ℝ) : 0 < 1 + 2 * a ^ 2 := by
  nlinarith [sq_nonneg a]

theorem halfLine_denominator_pos (r a : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 2 + 4 * (1 - r ^ 2) * a ^ 2 := by
  have hr2 := square_lt_one r hr0 hr1
  have hnonneg := mul_nonneg (by linarith : 0 ≤ 4 * (1 - r ^ 2)) (sq_nonneg a)
  linarith

theorem halfLineChange_sq (a : ℝ) :
    halfLineChange a ^ 2 = 2 * a ^ 2 / (1 + 2 * a ^ 2) := by
  unfold halfLineChange parameterScale
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt (change_denominator_pos a).le]
  ring

theorem halfLineChange_mem_Icc (a : ℝ) (ha : 0 ≤ a) :
    halfLineChange a ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ halfLineChange a := by
    unfold halfLineChange parameterScale
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ha (Real.sqrt_nonneg _))
  have hsquare : halfLineChange a ^ 2 < 1 := by
    rw [halfLineChange_sq]
    apply (div_lt_one (change_denominator_pos a)).2
    linarith
  exact ⟨hnonneg, by nlinarith⟩

theorem hasDerivAt_halfLineChange (a : ℝ) :
    HasDerivAt halfLineChange (Real.sqrt 2 / Real.sqrt (1 + 2 * a ^ 2) ^ 3) a := by
  have hp := hasDerivAt_parameterScale 1 2 (by norm_num) (by norm_num) a
  have hmul := hasDerivAt_const_mul (x := parameterScale 1 2 a) (Real.sqrt 2)
  have hd := hmul.comp a hp
  convert hd using 1
  · funext x
    rfl
  · simp [div_eq_mul_inv]

theorem tendsto_halfLineChange : Tendsto halfLineChange atTop (𝓝 (1 : ℝ)) := by
  have hroot : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  change Tendsto (fun x : ℝ => Real.sqrt 2 * parameterScale 1 2 x) atTop (𝓝 (1 : ℝ))
  simpa [div_eq_mul_inv, hroot] using
    (tendsto_parameterScale 1 2 (by norm_num) (by norm_num)).const_mul (Real.sqrt 2)

@[simp]
theorem halfLineChange_zero : halfLineChange 0 = 0 := by
  simp [halfLineChange, parameterScale]

theorem halfLineKernel_nonneg (r a : ℝ) : 0 ≤ halfLineKernel r a := by
  unfold halfLineKernel
  exact div_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

/-- The Jacobian and the two square-root radicands are simplified algebraically
before any integral identity is used. -/
theorem halfLineKernel_change_identity (r a : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / 2 : ℝ) * corrKernel r (halfLineChange a) *
      (Real.sqrt 2 / Real.sqrt (1 + 2 * a ^ 2) ^ 3) = halfLineKernel r a := by
  have hD := change_denominator_pos a
  have hC := halfLine_denominator_pos r a hr0 hr1
  have hS : Real.sqrt (1 + 2 * a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  have hT : Real.sqrt (2 + 4 * (1 - r ^ 2) * a ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hC)
  have hE : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hweight : 1 - halfLineChange a ^ 2 = 1 / (1 + 2 * a ^ 2) := by
    rw [halfLineChange_sq]
    field_simp [ne_of_gt hD]
    ring
  have hrad : 1 - r ^ 2 * halfLineChange a ^ 2 =
      (2 + 4 * (1 - r ^ 2) * a ^ 2) / (2 * (1 + 2 * a ^ 2)) := by
    rw [halfLineChange_sq]
    field_simp [ne_of_gt hD]
    ring
  have hroot : Real.sqrt (1 - r ^ 2 * halfLineChange a ^ 2) =
      Real.sqrt (2 + 4 * (1 - r ^ 2) * a ^ 2) /
        (Real.sqrt 2 * Real.sqrt (1 + 2 * a ^ 2)) := by
    rw [hrad, Real.sqrt_div hC.le, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hcube : Real.sqrt (1 + 2 * a ^ 2) ^ 3 =
      (1 + 2 * a ^ 2) * Real.sqrt (1 + 2 * a ^ 2) := by
    calc
      Real.sqrt (1 + 2 * a ^ 2) ^ 3 =
          Real.sqrt (1 + 2 * a ^ 2) ^ 2 * Real.sqrt (1 + 2 * a ^ 2) := by ring
      _ = (1 + 2 * a ^ 2) * Real.sqrt (1 + 2 * a ^ 2) := by
        rw [Real.sq_sqrt hD.le]
  unfold corrKernel halfLineKernel
  rw [hweight, hroot, hcube]
  field_simp [ne_of_gt hD, hS, hT, hE]
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

theorem measurable_corrKernel (r : ℝ) : Measurable (corrKernel r) := by
  unfold corrKernel
  fun_prop

theorem continuousAt_corrKernel (r u : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : ContinuousAt (corrKernel r) u := by
  unfold corrKernel
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact ne_of_gt (Real.sqrt_pos.2 (radicand_pos r u hr0 hr1 hu))

theorem intervalIntegrable_corrKernel_to_change (r a : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : 0 ≤ a) : IntervalIntegrable (corrKernel r) volume 0 (halfLineChange a) := by
  have hchange := halfLineChange_mem_Icc a ha
  apply ContinuousOn.intervalIntegrable_of_Icc hchange.1
  apply (corrKernel_continuousOn r hr0 hr1).mono
  intro u hu
  exact ⟨hu.1, hu.2.trans hchange.2⟩

theorem hasDerivAt_halfLinePrimitive (r a : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : 0 ≤ a) : HasDerivAt (halfLinePrimitive r) (halfLineKernel r a) a := by
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_corrKernel_to_change r a hr0 hr1 ha)
    (measurable_corrKernel r).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_corrKernel r (halfLineChange a) hr0 hr1 (halfLineChange_mem_Icc a ha))
  have hd := (hFTC.comp a (hasDerivAt_halfLineChange a)).const_mul (1 / 2 : ℝ)
  have hvalue : (1 / 2 : ℝ) * (corrKernel r (halfLineChange a) *
      (Real.sqrt 2 / Real.sqrt (1 + 2 * a ^ 2) ^ 3)) = halfLineKernel r a := by
    rw [← mul_assoc]
    exact halfLineKernel_change_identity r a hr0 hr1
  change HasDerivAt (halfLinePrimitive r)
    ((1 / 2 : ℝ) * (corrKernel r (halfLineChange a) *
      (Real.sqrt 2 / Real.sqrt (1 + 2 * a ^ 2) ^ 3))) a at hd
  rw [hvalue] at hd
  exact hd

theorem tendsto_halfLinePrimitive (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (halfLinePrimitive r) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, corrKernel r u)) := by
  have hint : IntervalIntegrable (corrKernel r) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (corrKernel_continuousOn r hr0 hr1)
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint
    (measurable_corrKernel r).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_corrKernel r 1 hr0 hr1 ⟨by norm_num, le_rfl⟩)
  exact ((hFTC.continuousAt.tendsto).comp tendsto_halfLineChange).const_mul (1 / 2 : ℝ)

@[simp]
theorem halfLinePrimitive_zero (r : ℝ) : halfLinePrimitive r 0 = 0 := by
  simp [halfLinePrimitive]

/-- Independent integrability of the actual half-line kernel. -/
theorem integrable_halfLineKernel_Ioi (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (halfLineKernel r) (Set.Ioi (0 : ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := halfLinePrimitive r)
    (l := (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, corrKernel r u)
  · intro a ha
    exact hasDerivAt_halfLinePrimitive r a hr0 hr1 ha
  · intro a _
    exact halfLineKernel_nonneg r a
  · exact tendsto_halfLinePrimitive r hr0 hr1

/-- R08 (12)--(14), with the coefficient `1/2` and the genuine Lebesgue
half-line integral justified by the primitive and its derivative. -/
theorem halfLineKernel_integral_eq_corrKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ a in Set.Ioi (0 : ℝ), 1 /
      ((1 + 2 * a ^ 2) ^ 2 * Real.sqrt (2 + 4 * (1 - r ^ 2) * a ^ 2))) =
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, corrKernel r u := by
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := halfLinePrimitive r) (f' := halfLineKernel r)
    (fun a ha => hasDerivAt_halfLinePrimitive r a hr0 hr1 ha)
    (integrable_halfLineKernel_Ioi r hr0 hr1)
    (tendsto_halfLinePrimitive r hr0 hr1)
  simpa only [halfLineKernel, halfLinePrimitive_zero, sub_zero] using hint

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianHalfLineChange

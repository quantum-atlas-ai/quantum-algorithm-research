import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCapRotation
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# Exact negative-gain positive part under the actual independent Gaussian law

This kernel is the negative part of the PAPER-normalized matching gain:
`max (u/2 * ((1+u)*T - 1)) 0`. In particular, its factor is `u/2`.
It is not silently converted to the statement-normalized Hamiltonian's gain.

For every `u > 0`, the kernel lies in `[0,u^2/2]`. The Bochner layer-cake
theorem therefore applies to a proved integrable, nonnegative function.
Only thresholds strictly between zero and `u^2/2` use the positive cap law;
larger thresholds, including the upper endpoint, have empty strict-tail sets.

No full uniform-direction law, tail-integral value, or density identity is
assumed here.
-/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIndependentTail

open GaussianPairModel GaussianDirectionCapRotation

noncomputable section

def independentTailKernel (u : ℝ) (p : E × E) : ℝ :=
  max (u / 2 * ((1 + u) * directionInner p - 1)) 0

def capThreshold (u z : ℝ) : ℝ := (1 + 2 * z / u) / (1 + u)

def tailLine (u z : ℝ) : ℝ := (u - 2 * z / u) / (2 * (1 + u))

theorem independentTailKernel_nonneg (u : ℝ) (p : E × E) :
    0 ≤ independentTailKernel u p := le_max_right _ _

theorem independentTailKernel_le (u : ℝ) (hu : 0 < u) (p : E × E) :
    independentTailKernel u p ≤ u ^ 2 / 2 := by
  have hT := (directionInner_mem_Icc p).2
  have hmul : (1 + u) * directionInner p ≤ (1 + u) * 1 :=
    mul_le_mul_of_nonneg_left hT (by linarith)
  have hgain : (1 + u) * directionInner p - 1 ≤ u := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hgain (by linarith : 0 ≤ u / 2)
  apply max_le
  · nlinarith [hscaled]
  · positivity

@[fun_prop]
theorem measurable_independentTailKernel (u : ℝ) : Measurable (independentTailKernel u) := by
  unfold independentTailKernel
  fun_prop

/-- Integrability of the actual bounded kernel under the actual probability
measure, before the layer-cake formula is used. -/
theorem integrable_independentTailKernel (u : ℝ) (hu : 0 < u) :
    Integrable (independentTailKernel u) baseMeasure := by
  refine ⟨(measurable_independentTailKernel u).aestronglyMeasurable,
    HasFiniteIntegral.of_mem_Icc 0 (u ^ 2 / 2) ?_⟩
  exact Filter.Eventually.of_forall fun p =>
    ⟨independentTailKernel_nonneg u p, independentTailKernel_le u hu p⟩

theorem capThreshold_pos (u z : ℝ) (hu : 0 < u) (hz : 0 < z) :
    0 < capThreshold u z := by
  unfold capThreshold
  positivity

theorem capThreshold_lt_one (u z : ℝ) (hu : 0 < u) (hz : z < u ^ 2 / 2) :
    capThreshold u z < 1 := by
  have hdiv : 2 * z / u < u := (div_lt_iff₀ hu).2 (by nlinarith [hz])
  unfold capThreshold
  apply (div_lt_iff₀ (by linarith : 0 < 1 + u)).2
  linarith

private theorem tailLine_nonneg (u z : ℝ) (hu : 0 < u) (hz : z < u ^ 2 / 2) :
    0 ≤ tailLine u z := by
  have hdiv : 2 * z / u < u := (div_lt_iff₀ hu).2 (by nlinarith [hz])
  exact (div_pos (sub_pos.mpr hdiv) (by positivity : 0 < 2 * (1 + u))).le

/-- Positive level sets of the gain kernel are precisely positive direction
caps. The strict positivity of `z` removes the zero branch of `max`. -/
theorem independentTailKernel_gt_iff
    (u z : ℝ) (hu : 0 < u) (hz : 0 < z) (p : E × E) :
    z < independentTailKernel u p ↔ capThreshold u z < directionInner p := by
  have hznot : ¬ z < 0 := not_lt.mpr hz.le
  simp only [independentTailKernel, lt_max_iff, hznot, or_false]
  have hfactor : 0 < u * (1 + u) / 2 := by positivity
  have hid : u / 2 * ((1 + u) * directionInner p - 1) - z =
      (u * (1 + u) / 2) * (directionInner p - capThreshold u z) := by
    unfold capThreshold
    field_simp [hu.ne', (by linarith : (1 + u) ≠ 0)]
    ring
  constructor
  · intro h
    by_contra hn
    have hnonpos : directionInner p - capThreshold u z ≤ 0 :=
      sub_nonpos.mpr (le_of_not_gt hn)
    have hp := mul_nonpos_of_nonneg_of_nonpos hfactor.le hnonpos
    linarith [hid]
  · intro h
    have hp := mul_pos hfactor (sub_pos.mpr h)
    linarith [hid]

theorem independentTailKernel_tail_mass
    (u z : ℝ) (hu : 0 < u) (hz0 : 0 < z) (hzM : z < u ^ 2 / 2) :
    baseMeasure {p : E × E | z < independentTailKernel u p} =
      ENNReal.ofReal (tailLine u z) := by
  have hset : {p : E × E | z < independentTailKernel u p} =
      {p : E × E | capThreshold u z < directionInner p} := by
    ext p
    exact independentTailKernel_gt_iff u z hu hz0 p
  rw [hset, baseMeasure_directionInner_cap (capThreshold u z)
    (capThreshold_pos u z hu hz0) (capThreshold_lt_one u z hu hzM)]
  congr 1
  unfold capThreshold tailLine
  field_simp [hu.ne', (by linarith : (1 + u) ≠ 0)]
  ring

/-- Real-valued tail measures are obtained only after proving the explicit
right side is nonnegative. -/
theorem independentTailKernel_tail_real
    (u z : ℝ) (hu : 0 < u) (hz0 : 0 < z) (hzM : z < u ^ 2 / 2) :
    baseMeasure.real {p : E × E | z < independentTailKernel u p} = tailLine u z := by
  rw [measureReal_def, independentTailKernel_tail_mass u z hu hz0 hzM,
    ENNReal.toReal_ofReal (tailLine_nonneg u z hu hzM)]

theorem independentTailKernel_tail_real_zero
    (u z : ℝ) (hu : 0 < u) (hzM : u ^ 2 / 2 ≤ z) :
    baseMeasure.real {p : E × E | z < independentTailKernel u p} = 0 := by
  have hset : {p : E × E | z < independentTailKernel u p} = ∅ := by
    ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((independentTailKernel_le u hu p).trans hzM)
  rw [hset]
  simp

private theorem tailLine_antiderivative (u z : ℝ) :
    HasDerivAt (fun x : ℝ => (u * x - x ^ 2 / u) / (2 * (1 + u))) (tailLine u z) z := by
  have hd := (((hasDerivAt_id z).const_mul u).sub
    (((hasDerivAt_id z).pow 2).div_const u)).div_const (2 * (1 + u))
  unfold tailLine
  convert hd using 1
  · funext x
    simp only [Pi.sub_apply, id_eq, Pi.pow_apply]
  · simp only [id_eq, Pi.pow_apply, pow_one]
    ring

theorem tailLine_integral (u : ℝ) (hu : 0 < u) :
    (∫ z in Ioo (0 : ℝ) (u ^ 2 / 2), tailLine u z) = u ^ 3 / (8 * (1 + u)) := by
  have hc : Continuous (tailLine u) := by unfold tailLine; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => tailLine_antiderivative u z) (hc.intervalIntegrable 0 (u ^ 2 / 2))]
  simp only [mul_zero]
  field_simp [hu.ne', (by linarith : (1 + u) ≠ 0)]
  ring

/-- Exact negative-gain positive-part expectation under the actual independent
Gaussian pair measure. Only the positive-threshold cap law is consumed. -/
theorem independentTail_integral (u : ℝ) (hu : 0 < u) :
    (∫ p, independentTailKernel u p ∂baseMeasure) = u ^ 3 / (8 * (1 + u)) := by
  have hlayer := (integrable_independentTailKernel u hu).integral_eq_integral_meas_lt
    (Filter.Eventually.of_forall (independentTailKernel_nonneg u))
  have hprob (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) :
      baseMeasure.real {p : E × E | z < independentTailKernel u p} =
        (Ioo (0 : ℝ) (u ^ 2 / 2)).indicator (tailLine u) z := by
    by_cases hzM : z < u ^ 2 / 2
    · rw [independentTailKernel_tail_real u z hu hz hzM,
        indicator_of_mem (show z ∈ Ioo (0 : ℝ) (u ^ 2 / 2) from ⟨hz, hzM⟩)]
    · rw [independentTailKernel_tail_real_zero u z hu (le_of_not_gt hzM),
        indicator_of_notMem (fun h => hzM h.2)]
  calc
    (∫ p, independentTailKernel u p ∂baseMeasure) =
        ∫ z in Ioi (0 : ℝ), baseMeasure.real {p : E × E | z < independentTailKernel u p} :=
      hlayer
    _ = ∫ z in Ioi (0 : ℝ), (Ioo (0 : ℝ) (u ^ 2 / 2)).indicator (tailLine u) z :=
      setIntegral_congr_fun measurableSet_Ioi hprob
    _ = ∫ z in Ioo (0 : ℝ) (u ^ 2 / 2), tailLine u z := by
      have hset : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) (u ^ 2 / 2) =
          Ioo (0 : ℝ) (u ^ 2 / 2) :=
        inter_eq_right.mpr (fun _ h => h.1)
      rw [setIntegral_indicator measurableSet_Ioo, hset]
    _ = u ^ 3 / (8 * (1 + u)) := tailLine_integral u hu

/-- Concrete consumer at the rational entanglement parameter of this route. -/
theorem independentTail_integral_seven_twentyfive :
    (∫ p, independentTailKernel (7 / 25) p ∂baseMeasure) = (343 / 160000 : ℝ) := by
  rw [independentTail_integral (7 / 25) (by norm_num)]
  norm_num

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIndependentTail

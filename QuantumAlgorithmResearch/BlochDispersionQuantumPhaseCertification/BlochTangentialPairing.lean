module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTangentialModeField
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochHalfIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Weighted mode pairings in the actual tangential profile
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

private theorem loP {x : ℝ} (hx : x ∈ uIoc (0 : ℝ) (1/4)) : tangentialProfile x = 1 := by
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
  have h : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx.1],hx.2⟩
  rw [tangentialProfile,ite_eq_left h]

private theorem hiP {x : ℝ} (hx : x ∈ uIoc (1/4 : ℝ) (1/2)) : tangentialProfile x = 4097/4096 := by
  rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
  have h : x ∉ Ioc (-(1/4 : ℝ)) (1/4) := fun h => (not_le_of_gt hx.1) h.2
  rw [tangentialProfile,ite_eq_right h]

private theorem lowMode (n : ℕ) {x : ℝ} (hx : x ∈ uIoc (0 : ℝ) (1/4)) :
    (tangentialOddField n).value x = (2*Real.sqrt (4097/8193))*Real.cos (quarterFrequency n*x) := by
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
  rw [tangentialOddField_value_pos n x hx.1.le,oddTangentialMode,ite_eq_left hx.2]
  rfl

private theorem highMode (n : ℕ) {x : ℝ} (hx : x ∈ uIoc (1/4 : ℝ) (1/2)) :
    (tangentialOddField n).value x =
      -(4096/4097)*(2*Real.sqrt (4097/8193))*Real.cos (quarterFrequency n*(1/2-x)) := by
  rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
  rw [tangentialOddField_value_pos n x (by linarith only [hx.1]),oddTangentialMode,
    ite_eq_right (not_le_of_gt hx.1)]
  rfl

/-- The mass of the tangential conductivity on one period. -/
public theorem tangentialProfile_integral :
    (∫ x, tangentialProfile x ∂cellMeasure) = 8193/8192 := by
  obtain ⟨hi,he⟩ := halfIntegral_fold tangentialProfile (fun _ => 1) (fun _ => 4097/4096)
    intervalIntegrable_const intervalIntegrable_const (fun _ hx => loP hx) (fun _ hx => hiP hx)
  rw [cellIntegral_even _ tangentialProfile_reflect_ae hi,he,intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  norm_num

/-- Every odd tangential mode has zero weighted mean. -/
public theorem tangentialOdd_weightedMean (n : ℕ) :
    (∫ x, tangentialProfile x*(tangentialOddField n).value x ∂cellMeasure) = 0 := by
  let A : ℝ := 2*Real.sqrt (4097/8193)
  let f := fun x => tangentialProfile x*(tangentialOddField n).value x
  let g := fun x => A*Real.cos (quarterFrequency n*x)
  let h := fun x => -A*Real.cos (quarterFrequency n*x)
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous (fun x : ℝ => h (1/2-x)) := by unfold h; fun_prop
  have hL : EqOn f g (uIoc 0 (1/4)) := by
    intro x hx
    unfold f g A
    rw [loP hx,lowMode n hx,one_mul]
  have hR : EqOn f (fun x => h (1/2-x)) (uIoc (1/4) (1/2)) := by
    intro x hx
    unfold f h A
    rw [hiP hx,highMode n hx]
    ring
  obtain ⟨hi,he⟩ := halfIntegral_fold f g h (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _) hL hR
  have href : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [tangentialProfile_reflect_ae] with x hx
    rw [show f (-x) = tangentialProfile (-x)*(tangentialOddField n).value (-x) from rfl,
      hx,tangentialOddField_even]
  change (∫ x, f x ∂cellMeasure) = 0
  rw [cellIntegral_even f href hi,he,show h = fun x => -g x by funext x; unfold h g; ring,
    intervalIntegral.integral_neg,add_neg_cancel,mul_zero]

/-- The piecewise odd modes are orthonormal in the actual weighted
tangential mass. No spectral theorem for a different operator is used. -/
public theorem tangentialOdd_weightedGram (n m : ℕ) :
    (∫ x, tangentialProfile x*(tangentialOddField n).value x*(tangentialOddField m).value x ∂cellMeasure) =
      if n = m then 1 else 0 := by
  let A : ℝ := 2*Real.sqrt (4097/8193)
  let f := fun x => tangentialProfile x*(tangentialOddField n).value x*(tangentialOddField m).value x
  let C := fun x => Real.cos (quarterFrequency n*x)*Real.cos (quarterFrequency m*x)
  let g := fun x => A^2*C x
  let h := fun x => (4096/4097)*A^2*C x
  have hg : Continuous g := by unfold g C; fun_prop
  have hh : Continuous (fun x : ℝ => h (1/2-x)) := by unfold h C; fun_prop
  have hL : EqOn f g (uIoc 0 (1/4)) := by
    intro x hx
    unfold f g C A
    rw [loP hx,lowMode n hx,lowMode m hx]
    ring
  have hR : EqOn f (fun x => h (1/2-x)) (uIoc (1/4) (1/2)) := by
    intro x hx
    unfold f h C A
    rw [hiP hx,highMode n hx,highMode m hx]
    ring
  obtain ⟨hi,he⟩ := halfIntegral_fold f g h (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _) hL hR
  have href : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [tangentialProfile_reflect_ae] with x hx
    unfold f
    rw [hx,tangentialOddField_even,tangentialOddField_even]
  change (∫ x, f x ∂cellMeasure) = _
  rw [cellIntegral_even f href hi,he]
  unfold g h C
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,quarter_cos_ortho]
  have hA : A^2 = 4*(4097/8193 : ℝ) := by
    unfold A
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hA]
  split <;> norm_num

private theorem source_norm_bound {M : ℕ} (label : Option (Fin M)) (y x : ℝ) :
    ‖materialGaugePotential label y x-4097/2731‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact materialGaugeSource_bound label y x

/-- Projection of the real two-dimensional gauge source onto a positive
odd tangential mode equals the same affine normal forcing. -/
public theorem tangentialOdd_source_pairing {M : ℕ} (label : Option (Fin M)) (n : ℕ) (y : ℝ) :
    (∫ x, (tangentialOddField n).value x*(materialGaugePotential label y x-4097/2731) ∂cellMeasure) =
      modeSource (modeAlpha (2*n+1)) (modeBeta (2*n+1)) (normalProfile label) y := by
  let z := fun x => materialGaugePotential label y x-4097/2731
  let f := fun x => (tangentialOddField n).value x*z x
  have hpM : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  have hz : Measurable z := ((measurable_const.mul hpM.inv).mul_const _).sub_const _
  have hInt : Integrable f cellMeasure := by
    refine ((tangentialOddField n).valueL2.integrable (by norm_num)).norm.mono' ?_ ?_
    · exact (tangentialOddField n).valueL2.aestronglyMeasurable.mul hz.aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      change ‖(tangentialOddField n).value x*z x‖ ≤ ‖(tangentialOddField n).value x‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (source_norm_bound label y x)
        (norm_nonneg ((tangentialOddField n).value x))).trans_eq (mul_one _)
  have hi : IntervalIntegrable f volume 0 (1/2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
    have hOn : IntegrableOn f (Ioc (-(1/2 : ℝ)) (1/2)) volume := hInt
    exact hOn.mono_set (fun x hx => ⟨by linarith only [hx.1],hx.2⟩)
  have he : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [tangentialProfile_reflect_ae] with x hx
    unfold f z materialGaugePotential
    rw [hx,tangentialOddField_even]
  change (∫ x, f x ∂cellMeasure) = _
  rw [cellIntegral_even f he hi,← oddTangentialMode_source label (2*n+1) (by omega) y]
  congr 1
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall fun x hx => ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hx
  unfold f z
  rw [tangentialOddField_value_pos n x hx.1.le]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

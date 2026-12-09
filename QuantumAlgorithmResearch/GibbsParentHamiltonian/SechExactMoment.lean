module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechMoment
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# The exact second moment of the physical sech time measure

The existing Fourier identity and the already certified integrable second
moment permit two differentiations under the integral. The original density
has mass one half; all moment statements here use its normalization `2g`.
-/

open MeasureTheory Set
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The first absolute moment follows from mass and the integrable second moment. -/
theorem sechTime_firstAbsMoment_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * |t|) := by
  have hdom := ((sechTimeDensity_integrable hβ).const_mul 2).add
    (sechTime_secondMoment_integrable hβ)
  apply hdom.mono_nonneg
  · exact (((sechTimeDensity_continuous hβ).const_mul 2).mul
      continuous_abs).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      mul_nonneg (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
        (abs_nonneg t)
  · exact Filter.Eventually.of_forall fun t => by
      have ht : |t| ≤ 1 + t ^ 2 := by
        apply abs_le.mpr
        constructor <;> nlinarith only [sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg t]
      simpa only [Pi.add_apply, mul_add, mul_one] using
        mul_le_mul_of_nonneg_left ht
          (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)

/-- The real Fourier transform uses the original Bohr phase and normalized mass one. -/
theorem integral_two_mul_sechTimeDensity_cos {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * Real.cos (ν * t)) =
      1 / Real.cosh (β * ν / 4) := by
  have h := congrArg Complex.re (integral_sechTimeDensity_bohrPhase hβ ν)
  have hre := Complex.reCLM.integral_comp_comm
    (integrable_sechTimeDensity_bohrPhase hβ ν)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  have hreal : (∫ t : ℝ, sechTimeDensity β t * Real.cos (ν * t)) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ν := by
    simpa [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.exp_re] using h
  simp_rw [mul_assoc]
  rw [integral_const_mul, hreal]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel
  field_simp [ne_of_gt (Real.cosh_pos (β * ν / 4))]

private theorem sechTime_cos_integrable {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * Real.cos (ν * t)) := by
  apply ((sechTimeDensity_integrable hβ).const_mul 2).mono'
  · exact (((sechTimeDensity_continuous hβ).const_mul 2).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      have ha : 0 ≤ 2 * sechTimeDensity β t :=
        mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ν * t)) ha

private theorem sechTime_cosIntegral_deriv_data {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    Integrable (fun t : ℝ => -((2 * sechTimeDensity β t) * t) * Real.sin (ν * t)) ∧
      HasDerivAt (fun u : ℝ => ∫ t : ℝ,
        (2 * sechTimeDensity β t) * Real.cos (u * t))
        (∫ t : ℝ, -((2 * sechTimeDensity β t) * t) * Real.sin (ν * t)) ν := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t : ℝ => (2 * sechTimeDensity β t) * Real.cos (u * t))
    (F' := fun u t : ℝ => -((2 * sechTimeDensity β t) * t) * Real.sin (u * t))
    (bound := fun t : ℝ => (2 * sechTimeDensity β t) * |t|)
    (s := Set.univ) (by simp) ?_ (sechTime_cos_integrable hβ ν) ?_ ?_
    (sechTime_firstAbsMoment_integrable hβ) ?_
  · exact Filter.Eventually.of_forall fun u =>
      (sechTime_cos_integrable hβ u).aestronglyMeasurable
  · exact (((((sechTimeDensity_continuous hβ).const_mul 2).mul continuous_id).neg).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t u _ => by
      have ha : 0 ≤ 2 * sechTimeDensity β t :=
        mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg ha]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.abs_sin_le_one (u * t)) (mul_nonneg ha (abs_nonneg t))
  · exact Filter.Eventually.of_forall fun t u _ => by
      have hlin : HasDerivAt (fun v : ℝ => v * t) t u := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id u).mul_const t
      convert ((Real.hasDerivAt_cos (u * t)).comp u hlin).const_mul
        (2 * sechTimeDensity β t) using 1
      · funext x
        simp [Function.comp_def, mul_comm]
      · ring

private theorem hasDerivAt_sechTime_sinIntegral {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t : ℝ,
      -((2 * sechTimeDensity β t) * t) * Real.sin (u * t))
      (∫ t : ℝ, -((2 * sechTimeDensity β t) * t ^ 2) * Real.cos (ν * t)) ν := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t : ℝ => -((2 * sechTimeDensity β t) * t) * Real.sin (u * t))
    (F' := fun u t : ℝ => -((2 * sechTimeDensity β t) * t ^ 2) * Real.cos (u * t))
    (bound := fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2)
    (s := Set.univ) (by simp) ?_ (sechTime_cosIntegral_deriv_data hβ ν).1 ?_ ?_
    (sechTime_secondMoment_integrable hβ) ?_).2
  · exact Filter.Eventually.of_forall fun u =>
      (sechTime_cosIntegral_deriv_data hβ u).1.aestronglyMeasurable
  · exact (((((sechTimeDensity_continuous hβ).const_mul 2).mul
      (continuous_id.pow 2)).neg).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t u _ => by
      have ha : 0 ≤ 2 * sechTimeDensity β t :=
        mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg (sq_nonneg t)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.abs_cos_le_one (u * t)) (mul_nonneg ha (sq_nonneg t))
  · exact Filter.Eventually.of_forall fun t u _ => by
      have hlin : HasDerivAt (fun v : ℝ => v * t) t u := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id u).mul_const t
      convert ((Real.hasDerivAt_sin (u * t)).comp u hlin).const_mul
        (-((2 * sechTimeDensity β t) * t)) using 1
      · funext x
        simp [Function.comp_def, mul_comm]
      · ring

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_inv_cosh_mul (c ν : ℝ) :
    HasDerivAt (fun u : ℝ => 1 / Real.cosh (c * u))
      (-(Real.sinh (c * ν) * c) / Real.cosh (c * ν) ^ 2) ν := by
  have hlin : HasDerivAt (fun u : ℝ => c * u) c ν := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id ν).const_mul c
  simpa only [one_div, Function.comp_def] using
    ((Real.hasDerivAt_cosh (c * ν)).comp ν hlin).fun_inv (ne_of_gt (Real.cosh_pos (c * ν)))

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_inv_cosh_deriv_zero (c : ℝ) :
    HasDerivAt (fun u : ℝ => -(Real.sinh (c * u) * c) / Real.cosh (c * u) ^ 2)
      (-(c ^ 2)) 0 := by
  have hlin : HasDerivAt (fun u : ℝ => c * u) c 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hs := ((Real.hasDerivAt_sinh (c * 0)).comp 0 hlin).mul_const c
  have hc := ((Real.hasDerivAt_cosh (c * 0)).comp 0 hlin).fun_pow 2
  have hd := hs.fun_neg.fun_div hc (by simp : Real.cosh (c * 0) ^ 2 ≠ 0)
  simpa [pow_two, Function.comp_def] using hd

/-- The exact normalized second moment of the original half-mass sech density. -/
theorem integral_sechTime_secondMoment_eq {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) = β ^ 2 / 16 := by
  have hF : (fun ν : ℝ => ∫ t : ℝ,
      (2 * sechTimeDensity β t) * Real.cos (ν * t)) =
      (fun ν : ℝ => 1 / Real.cosh ((β / 4) * ν)) := by
    funext ν
    rw [integral_two_mul_sechTimeDensity_cos hβ,
      show β * ν / 4 = (β / 4) * ν by ring]
  have hfirst (ν : ℝ) :
      (∫ t : ℝ, -((2 * sechTimeDensity β t) * t) * Real.sin (ν * t)) =
        -(Real.sinh ((β / 4) * ν) * (β / 4)) / Real.cosh ((β / 4) * ν) ^ 2 := by
    have hint := (sechTime_cosIntegral_deriv_data hβ ν).2
    rw [hF] at hint
    exact hint.unique (hasDerivAt_inv_cosh_mul (β / 4) ν)
  have hF' : (fun ν : ℝ => ∫ t : ℝ,
      -((2 * sechTimeDensity β t) * t) * Real.sin (ν * t)) =
      (fun ν : ℝ => -(Real.sinh ((β / 4) * ν) * (β / 4)) /
        Real.cosh ((β / 4) * ν) ^ 2) := funext hfirst
  have hsecond := hasDerivAt_sechTime_sinIntegral hβ 0
  rw [hF'] at hsecond
  have hvalue := hsecond.unique (hasDerivAt_inv_cosh_deriv_zero (β / 4))
  have hmoment : (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) = (β / 4) ^ 2 := by
    simpa only [zero_mul, Real.cos_zero, mul_one, integral_neg, neg_inj] using hvalue
  calc
    _ = (β / 4) ^ 2 := hmoment
    _ = β ^ 2 / 16 := by ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian

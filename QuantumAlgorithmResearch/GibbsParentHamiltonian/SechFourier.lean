module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianTransfer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# The physical sech time density

The Fourier identity is derived from the complex Beta integral by an actual
one-dimensional logistic change of variables. The density has mass `1/2`.
No Fourier identity or equivalent integral evaluation is assumed.
-/

open MeasureTheory Set
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped Real

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def sechTimeDensity (β t : ℝ) : ℝ :=
  1 / (β * Real.cosh (2 * Real.pi * t / β))

private noncomputable def sechLogistic (k t : ℝ) : ℝ :=
  Real.exp (k * t) / (1 + Real.exp (k * t))

private noncomputable def sechLogisticJacobian (k t : ℝ) : ℝ :=
  k * Real.exp (k * t) / (1 + Real.exp (k * t)) ^ 2

private theorem sechLogisticJacobian_pos {k : ℝ} (hk : 0 < k) (t : ℝ) :
    0 < sechLogisticJacobian k t := by
  unfold sechLogisticJacobian
  positivity

private theorem hasDerivAt_sechLogistic (k t : ℝ) :
    HasDerivAt (sechLogistic k) (sechLogisticJacobian k t) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (k * x))
      (Real.exp (k * t) * k) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul k).exp
  have hd := he.div (he.const_add 1) (by positivity : 1 + Real.exp (k * t) ≠ 0)
  convert hd using 1
  · funext x
    simp [sechLogistic]
  · dsimp [sechLogisticJacobian]
    ring

private theorem sechLogistic_injective {k : ℝ} (hk : 0 < k) :
    Function.Injective (sechLogistic k) := by
  intro x y h
  have hcross := (div_eq_div_iff
    (by positivity : 1 + Real.exp (k * x) ≠ 0)
    (by positivity : 1 + Real.exp (k * y) ≠ 0)).mp h
  have he : Real.exp (k * x) = Real.exp (k * y) := by nlinarith only [hcross]
  exact (mul_left_cancel₀ (ne_of_gt hk)) (Real.exp_injective he)

private theorem sechLogistic_image {k : ℝ} (hk : 0 < k) :
    sechLogistic k '' (Set.univ : Set ℝ) = Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, _, rfl⟩
    constructor
    · unfold sechLogistic
      positivity
    · unfold sechLogistic
      exact (div_lt_one (by positivity)).mpr (by linarith)
  · intro hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    refine ⟨Real.log (x / (1 - x)) / k, Set.mem_univ _, ?_⟩
    unfold sechLogistic
    rw [show k * (Real.log (x / (1 - x)) / k) = Real.log (x / (1 - x)) by
      field_simp [ne_of_gt hk]]
    rw [Real.exp_log (div_pos hx0 hx1)]
    field_simp [ne_of_gt hx1]
    ring

private noncomputable def sechBetaIntegrand (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)

private noncomputable def sechLogisticPullback (k : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (k : ℂ) * Complex.exp ((k * t : ℝ) * s) / (1 + (Real.exp (k * t) : ℂ))

private theorem sechLogistic_pullback (k t : ℝ) (s : ℂ) :
    (sechLogisticJacobian k t : ℂ) * sechBetaIntegrand s (sechLogistic k t) =
      sechLogisticPullback k s t := by
  let e := Real.exp (k * t)
  let d := 1 + e
  have he : 0 < e := Real.exp_pos _
  have hd : 0 < d := by dsimp [d]; positivity
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt he)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hσ : sechLogistic k t = e / d := rfl
  have h1σ : 1 - sechLogistic k t = 1 / d := by
    rw [hσ]
    dsimp [d]
    field_simp
    ring
  have h1σcast : (1 : ℂ) - (sechLogistic k t : ℂ) = ((1 / d : ℝ) : ℂ) := by
    exact_mod_cast h1σ
  have hlogσ : Complex.log (sechLogistic k t : ℂ) =
      ((k * t - Real.log d : ℝ) : ℂ) := by
    rw [hσ, ← Complex.ofReal_log (div_nonneg he.le hd.le),
      Real.log_div (ne_of_gt he) (ne_of_gt hd)]
    dsimp [e]
    rw [Real.log_exp]
  have hlog1σ : Complex.log (1 - (sechLogistic k t : ℂ)) =
      ((-Real.log d : ℝ) : ℂ) := by
    rw [h1σcast,
      ← Complex.ofReal_log (by positivity : 0 ≤ 1 / d), Real.log_div one_ne_zero (ne_of_gt hd),
      Real.log_one, zero_sub]
  have hσC : (sechLogistic k t : ℂ) ≠ 0 := by
    rw [hσ]
    exact_mod_cast (ne_of_gt (div_pos he hd))
  have h1σC : 1 - (sechLogistic k t : ℂ) ≠ 0 := by
    rw [h1σcast]
    exact_mod_cast (ne_of_gt (one_div_pos.mpr hd))
  have hp : sechBetaIntegrand s (sechLogistic k t) =
      Complex.exp ((k * t : ℝ) * s) / (e : ℂ) * (d : ℂ) := by
    unfold sechBetaIntegrand
    rw [Complex.cpow_def_of_ne_zero hσC, Complex.cpow_def_of_ne_zero h1σC,
      hlogσ, hlog1σ, ← Complex.exp_add]
    rw [show ((k * t - Real.log d : ℝ) : ℂ) * (s - 1) +
        ((-Real.log d : ℝ) : ℂ) * (-s) =
        (k * t : ℝ) * s - (k * t : ℝ) + (Real.log d : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_sub, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_log hd]
  rw [hp]
  dsimp only [sechLogisticJacobian, sechLogisticPullback]
  change ((k * e / d ^ 2 : ℝ) : ℂ) *
      (Complex.exp ((k * t : ℝ) * s) / (e : ℂ) * (d : ℂ)) =
    (k : ℂ) * Complex.exp ((k * t : ℝ) * s) / (1 + (e : ℂ))
  rw [show (1 : ℂ) + (e : ℂ) = (d : ℂ) by
    simp only [d, Complex.ofReal_add, Complex.ofReal_one]]
  push_cast
  field_simp [heC, hdC]

private theorem betaIntegral_eq_logisticIntegral {k : ℝ} (hk : 0 < k) (s : ℂ) :
    Complex.betaIntegral s (1 - s) = ∫ t : ℝ, sechLogisticPullback k s t := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun t _ => (hasDerivAt_sechLogistic k t).hasDerivWithinAt)
    (sechLogistic_injective hk).injOn (sechBetaIntegrand s)
  rw [sechLogistic_image hk, Measure.restrict_univ] at h
  simp_rw [abs_of_pos (sechLogisticJacobian_pos hk _), Complex.real_smul,
    sechLogistic_pullback] at h
  rw [← h, Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  unfold sechBetaIntegrand
  rw [show (1 - s) - 1 = -s by ring]

private theorem integrable_sechLogisticPullback {k : ℝ} (hk : 0 < k)
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    Integrable (sechLogisticPullback k s) := by
  have hb : IntegrableOn (sechBetaIntegrand s) (Set.Ioo 0 1) := by
    have hv : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have h := (Complex.betaIntegral_convergent hs hv).1.mono_set Ioo_subset_Ioc_self
    convert! h using 1
    funext x
    simp only [sechBetaIntegrand, show (1 - s) - 1 = -s by ring]
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun t _ => (hasDerivAt_sechLogistic k t).hasDerivWithinAt)
    (sechLogistic_injective hk).injOn (sechBetaIntegrand s)).mp
    (by simpa only [sechLogistic_image hk] using hb)
  simp_rw [abs_of_pos (sechLogisticJacobian_pos hk _), Complex.real_smul,
    sechLogistic_pullback] at h
  simpa only [integrableOn_univ] using h

private noncomputable def sechFourierParameter (β ν : ℝ) : ℂ :=
  (1 / 2 : ℂ) + ((β * ν / (4 * Real.pi) : ℝ) : ℂ) * Complex.I

private theorem sechFourierParameter_re (β ν : ℝ) :
    (sechFourierParameter β ν).re = 1 / 2 := by
  unfold sechFourierParameter
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  norm_num

private theorem betaIntegral_sechFourierParameter (β ν : ℝ) :
    Complex.betaIntegral (sechFourierParameter β ν) (1 - sechFourierParameter β ν) =
      (Real.pi : ℂ) / (Real.cosh (β * ν / 4) : ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _
    (by rw [sechFourierParameter_re]; norm_num)
    (by simp only [Complex.sub_re, Complex.one_re, sechFourierParameter_re]; norm_num),
    show sechFourierParameter β ν + (1 - sechFourierParameter β ν) = 1 by ring,
    Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub]
  congr 1
  rw [show (Real.pi : ℂ) * sechFourierParameter β ν =
      (Real.pi : ℂ) / 2 + ((β * ν / 4 : ℝ) : ℂ) * Complex.I by
    unfold sechFourierParameter
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
    Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
    one_mul, zero_mul, add_zero, Complex.cos_mul_I, ← Complex.ofReal_cosh]

private theorem exp_div_one_add_exp_two_mul (x : ℝ) :
    Real.exp x / (1 + Real.exp (2 * x)) = 1 / (2 * Real.cosh x) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * x) = Real.exp x * Real.exp x by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [Real.exp_ne_zero x]
  ring

private theorem sechLogisticPullback_eq_timeDensity {β : ℝ} (hβ : 0 < β)
    (ν t : ℝ) :
    sechLogisticPullback (4 * Real.pi / β) (sechFourierParameter β ν) t =
      ((2 * Real.pi : ℝ) : ℂ) * ((sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t) := by
  let k := 4 * Real.pi / β
  let a := 2 * Real.pi * t / β
  have harg : ((k * t : ℝ) : ℂ) * sechFourierParameter β ν =
      (a : ℂ) + ((ν * t : ℝ) : ℂ) * Complex.I := by
    dsimp [k, a, sechFourierParameter]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hβ),
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have hreal : k * Real.exp a / (1 + Real.exp (k * t)) =
      2 * Real.pi * sechTimeDensity β t := by
    rw [show k * t = 2 * a by dsimp [k, a]; ring]
    calc k * Real.exp a / (1 + Real.exp (2 * a)) =
        k * (Real.exp a / (1 + Real.exp (2 * a))) := by ring
      _ = k * (1 / (2 * Real.cosh a)) := by rw [exp_div_one_add_exp_two_mul]
      _ = 2 * Real.pi * sechTimeDensity β t := by
        dsimp [k, a, sechTimeDensity]
        field_simp [ne_of_gt hβ, ne_of_gt (Real.cosh_pos (2 * Real.pi * t / β))]
        ring
  change (k : ℂ) * Complex.exp (((k * t : ℝ) : ℂ) * sechFourierParameter β ν) /
      (1 + (Real.exp (k * t) : ℂ)) = _
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  calc (k : ℂ) * ((Real.exp a : ℂ) * Complex.exp (((ν * t : ℝ) : ℂ) * Complex.I)) /
        (1 + (Real.exp (k * t) : ℂ)) =
      ((k * Real.exp a / (1 + Real.exp (k * t)) : ℝ) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t := by
        unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
        push_cast
        ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * ((sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t) := by
      rw [hreal]
      push_cast
      ring

/-- Every physical sech-weighted real-time phase is Lebesgue integrable. -/
theorem integrable_sechTimeDensity_bohrPhase {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    Integrable (fun t : ℝ => (sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t) := by
  have hk : 0 < 4 * Real.pi / β := by positivity
  have hi := integrable_sechLogisticPullback hk (sechFourierParameter β ν)
    (by rw [sechFourierParameter_re]; norm_num)
    (by rw [sechFourierParameter_re]; norm_num)
  have hi' : Integrable (fun t : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ) * ((sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t)) := by
    exact hi.congr (ae_of_all _ fun t => sechLogisticPullback_eq_timeDensity hβ ν t)
  have hc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hi'' := hi'.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  convert hi'' using 1
  funext t
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The actual sech Fourier integral, with the physical mass `1/2`. -/
theorem integral_sechTimeDensity_bohrPhase {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    ∫ t : ℝ, (sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t = (Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ν : ℂ) := by
  have hk : 0 < 4 * Real.pi / β := by positivity
  have hB := betaIntegral_eq_logisticIntegral hk (sechFourierParameter β ν)
  simp_rw [sechLogisticPullback_eq_timeDensity hβ] at hB
  rw [integral_const_mul] at hB
  have hc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  apply mul_left_cancel₀ hc
  rw [← hB, betaIntegral_sechFourierParameter]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel
  push_cast
  have hcosh : (Real.cosh (β * ν / 4) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.cosh_pos (β * ν / 4)))
  field_simp

theorem sechTimeDensity_continuous {β : ℝ} (hβ : 0 < β) :
    Continuous (sechTimeDensity β) := by
  unfold sechTimeDensity
  apply continuous_const.div
    (by fun_prop : Continuous (fun t : ℝ => β * Real.cosh (2 * Real.pi * t / β)))
  intro t
  exact ne_of_gt (mul_pos hβ (Real.cosh_pos _))

theorem sechTimeDensity_pos {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 < sechTimeDensity β t := by
  unfold sechTimeDensity
  positivity

theorem sechTimeDensity_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (sechTimeDensity β) := by
  have h := (integrable_sechTimeDensity_bohrPhase hβ 0).re
  simpa [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase] using h

/-- The density used by the original parent source has total mass `1/2`. -/
theorem integral_sechTimeDensity {β : ℝ} (hβ : 0 < β) :
    ∫ t : ℝ, sechTimeDensity β t = 1 / 2 := by
  have h := congrArg Complex.re (integral_sechTimeDensity_bohrPhase hβ 0)
  have hre := Complex.reCLM.integral_comp_comm (integrable_sechTimeDensity_bohrPhase hβ 0)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  simpa [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel] using h

theorem integral_two_mul_sechTimeDensity {β : ℝ} (hβ : 0 < β) :
    ∫ t : ℝ, 2 * sechTimeDensity β t = 1 := by
  rw [integral_const_mul, integral_sechTimeDensity hβ]
  norm_num

end QuantumAlgorithmResearch.GibbsParentHamiltonian

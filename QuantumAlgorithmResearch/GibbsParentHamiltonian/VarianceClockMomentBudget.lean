import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockDensity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ActualConvolvedDensityDrift
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExponentialMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenIntegration
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! # Polynomial and exponential budgets for the normalized physical clock
The density is the true Gaussian–sech convolution on dimensionless time.
Polynomial weights of arbitrary degree are integrable at every rate below
2π. The bound includes both tails and retains its factorial explicitly. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def unitParentClockDensity (t : ℝ) : ℝ := 2*sechGaussianConvolution 1 t

theorem unitParentClockDensity_nonnegative (t : ℝ) : 0 ≤ unitParentClockDensity t := by
  unfold unitParentClockDensity sechGaussianConvolution
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => (sechTimeDensity_pos (by norm_num) _).le)

theorem unitParentClockDensity_continuous : Continuous unitParentClockDensity := by
  have h := (sechShiftMixture_regular (ckgPhaseMeasure 1) (2*Real.pi) (by positivity)).1.continuous
  simpa only [show unitParentClockDensity = sechShiftMixture (ckgPhaseMeasure 1) (2*Real.pi)
    by funext t; exact (actualGaussian_Sech_mixture_density_eq t).symm] using h

theorem unitParentClockDensity_even (t : ℝ) : unitParentClockDensity (-t)=unitParentClockDensity t := by
  unfold unitParentClockDensity sechGaussianConvolution
  congr 1
  rw [← integral_comp_neg_ckgPhaseMeasure 1 (fun s => sechTimeDensity 1 (-t-s))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [show -t- -x= -(t-x) by ring, sechTimeDensity_neg]

theorem integral_unitParentClock (f : ℝ → ℝ) :
    (∫ t, f t ∂physicalConvolvedTimeLaw 1) = ∫ t, unitParentClockDensity t*f t := by
  rw [physicalConvolvedTimeLaw_one_eq_withDensity]
  change (∫ t, f t ∂volume.withDensity (fun t => ENNReal.ofReal (unitParentClockDensity t))) = _
  rw [integral_withDensity_eq_integral_toReal_smul unitParentClockDensity_continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (unitParentClockDensity_nonnegative _), smul_eq_mul]

theorem integral_unitParentClock_neg (f : ℝ → ℝ) :
    (∫ t, f (-t) ∂physicalConvolvedTimeLaw 1) = ∫ t, f t ∂physicalConvolvedTimeLaw 1 := by
  simp only [integral_unitParentClock]
  calc
    _ = ∫ t : ℝ, (fun u => unitParentClockDensity u * f u) (-t) := by
      simp only [unitParentClockDensity_even]
    _ = _ := integral_neg_eq_self (fun u : ℝ => unitParentClockDensity u * f u) (volume : Measure ℝ)

private theorem varianceClock_abs_tail_integrable (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => |t|^m * Real.exp (-a*|t|)) := by
  let f := fun t : ℝ => |t|^m * Real.exp (-a*|t|)
  have hi : IntegrableOn f (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => t^m * Real.exp (-a*t)) (Ioi 0) := by
      simpa only [Real.rpow_natCast,Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(m:ℝ)) (b:=a) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))
          (by norm_num) ha)
    exact h.congr_fun (fun t ht => by dsimp [f]; rw [abs_of_pos ht]) measurableSet_Ioi
  have hn : IntegrableOn f (Iic 0) := by
    have he : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    refine (he.integrableOn_map_iff (f:=f) (s:=Iic (0:ℝ)) (μ:=volume)).mpr ?_
    simp only [Function.comp_def, f, abs_neg, Set.neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (f:=f) (b:=0)).mpr hi
  have h := hn.union hi
  rwa [Iic_union_Ioi,integrableOn_univ] at h

private theorem varianceClock_abs_tail_integral (m : ℕ) {a : ℝ} (ha : 0<a) :
    (∫ t : ℝ, |t|^m * Real.exp (-a*|t|)) = 2*(m.factorial:ℝ)/a^(m+1) := by
  rw [integral_comp_abs (f:=fun t : ℝ => t^m * Real.exp (-a*t))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m+1:ℕ)) (r := a) (by positivity) ha
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
    neg_mul] at h ⊢
  rw [show ((m:ℝ)+1) = ((m+1:ℕ):ℝ) by push_cast; ring] at h
  rw [Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  rw [h,one_div_pow]; ring

private theorem varianceClock_tail_dom (m : ℕ) (c t : ℝ) :
    unitParentClockDensity t * (|t|^m*Real.exp (c*|t|)) ≤
      (4*Real.exp (Real.pi^2/4))*(|t|^m*Real.exp (-(2*Real.pi-c)*|t|)) := by
  have h := sechGaussianConvolution_le (by norm_num : (0:ℝ)<1) t
  have h1 := two_mul_sechTimeDensity_mul_exp_le (β:=1) (c:=c) (by norm_num) t
  simp only [div_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h
    (show 0≤ 2*(|t|^m*Real.exp (c*|t|)) by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0≤ Real.exp (Real.pi^2/4)*|t|^m by positivity)
  unfold unitParentClockDensity
  linarith only [h2,h3]

/-- A fully quantified, actual-law bound simultaneously supplies integrability
and a usable upper endpoint for the integrated Taylor remainder. -/
theorem varianceClock_exp_abs_moment (m : ℕ) {c : ℝ} (hc : c<2*Real.pi) :
    Integrable (fun t : ℝ => |t|^m*Real.exp (c*|t|)) (physicalConvolvedTimeLaw 1) ∧
    (∫ t : ℝ, |t|^m*Real.exp (c*|t|) ∂physicalConvolvedTimeLaw 1) ≤
      (8*Real.exp (Real.pi^2/4))*(m.factorial:ℝ)/(2*Real.pi-c)^(m+1) := by
  let f := fun t : ℝ => |t|^m*Real.exp (c*|t|)
  have ha := sub_pos.mpr hc
  have hT := (varianceClock_abs_tail_integrable m ha).const_mul (4*Real.exp (Real.pi^2/4))
  have hb : ∀ t, unitParentClockDensity t * f t ≤ _ := varianceClock_tail_dom m c
  have hI : Integrable (fun t => unitParentClockDensity t*f t) := by
    apply hT.mono'
    · exact (unitParentClockDensity_continuous.mul (by dsimp [f]; fun_prop)).aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unitParentClockDensity_nonnegative t)
        (show 0≤f t by dsimp [f]; positivity))]
      exact hb t
  constructor
  · rw [physicalConvolvedTimeLaw_one_eq_withDensity]
    change Integrable f (volume.withDensity (fun t => ENNReal.ofReal (unitParentClockDensity t)))
    rw [integrable_withDensity_iff_integrable_smul' unitParentClockDensity_continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (unitParentClockDensity_nonnegative _),smul_eq_mul] using hI
  · rw [integral_unitParentClock]
    apply (integral_mono hI hT hb).trans
    rw [integral_const_mul,varianceClock_abs_tail_integral m ha]
    exact le_of_eq (by ring)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

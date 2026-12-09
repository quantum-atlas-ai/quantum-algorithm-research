import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExactMoment

/-! # Moment matching for the concrete two-point physical time law
The probability and weights here describe parent time only. The Gaussian
proposal filter remains inside each actual DLL energy. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def varianceClockRadius : ℝ := Real.sqrt 3/4

theorem varianceClockRadius_pos : 0<varianceClockRadius := by unfold varianceClockRadius; positivity
theorem varianceClockRadius_sq : varianceClockRadius^2 = 3/16 := by
  unfold varianceClockRadius
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  norm_num

theorem varianceClock_unit_pow_integrable (n : ℕ) :
    Integrable (fun u : ℝ => u^n) (physicalConvolvedTimeLaw 1) := by
  have hi : Integrable (fun u : ℝ => |u|^n) (physicalConvolvedTimeLaw 1) := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using
      (varianceClock_exp_abs_moment n (c:=0) (by positivity)).1
  exact hi.mono' (by fun_prop) (ae_of_all _ fun u => by simp [Real.norm_eq_abs])

theorem varianceClock_unit_mean :
    (∫ u : ℝ, u ∂physicalConvolvedTimeLaw 1) = 0 := by
  have h : (∫ u : ℝ, -u ∂physicalConvolvedTimeLaw 1) =
      ∫ u : ℝ, u ∂physicalConvolvedTimeLaw 1 := integral_unitParentClock_neg (fun u => u)
  rw [integral_neg] at h
  linarith

theorem varianceClock_unit_third :
    (∫ u : ℝ, u^3 ∂physicalConvolvedTimeLaw 1) = 0 := by
  have h := integral_unitParentClock_neg (fun u : ℝ => u^3)
  simp only [show ∀ u : ℝ, (-u)^3 = -(u^3) by intro u; ring, integral_neg] at h
  linarith

private theorem normalizedSech_square_integrable :
    Integrable (fun t : ℝ => t^2) (normalizedPhysicalSechLaw 1) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((2:ℝ)*sechTimeDensity 1 t)) :=
    ((continuous_const.mul (sechTimeDensity_continuous (by norm_num : (0:ℝ)<1)) :
      Continuous (fun t => (2:ℝ)*sechTimeDensity 1 t)).measurable).ennreal_ofReal
  unfold normalizedPhysicalSechLaw
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sechTimeDensity_pos (by norm_num : (0:ℝ)<1) _).le),smul_eq_mul] using
      sechTime_secondMoment_integrable (by norm_num : (0:ℝ)<1)

theorem varianceClock_unit_second :
    (∫ u : ℝ, u^2 ∂physicalConvolvedTimeLaw 1) = 3/16 := by
  let γ := ckgPhaseMeasure 1
  let ν := normalizedPhysicalSechLaw 1
  letI : IsProbabilityMeasure ν := normalizedPhysicalSechLaw_probability (by norm_num)
  letI : IsProbabilityMeasure γ := ckgPhaseMeasure_isProbabilityMeasure _
  have hs : Integrable (fun t : ℝ => t^2) ν := normalizedSech_square_integrable
  have hs1 : Integrable (fun t : ℝ => t) ν := by
    apply ((integrable_const (1:ℝ)).add hs).mono' (by fun_prop)
    filter_upwards [] with u
    change ‖u‖ ≤ 1+u^2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1)]
  have hm1 : (∫ y : ℝ, y ∂ν)=0 := by
    dsimp only [ν]
    rw [integral_normalizedPhysicalSechLaw (by norm_num)]
    have h := integral_neg_eq_self (fun y : ℝ => (2*sechTimeDensity 1 y)*y) volume
    simp only [sechTimeDensity_neg,mul_neg,integral_neg] at h
    linarith
  have hm2 : (∫ y : ℝ, y^2 ∂ν)=1/16 := by
    dsimp only [ν]
    rw [integral_normalizedPhysicalSechLaw (by norm_num),integral_sechTime_secondMoment_eq (by norm_num)]
    norm_num
  let v : NNReal := NNReal.mk ((1:ℝ)^2/8) (by norm_num)
  have hg : (∫ y : ℝ, y^2 ∂γ)=1/8 := by
    have hh := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hh
    simpa [γ,ckgPhaseMeasure,v] using hh
  have hgi : Integrable (fun y : ℝ => y^2) γ := by
    have h := (memLp_id_gaussianReal (μ:=0) (v:=v) 2).integrable_norm_rpow (by norm_num) (by norm_num)
    apply h.mono' (by fun_prop)
    filter_upwards [] with y
    simp [Real.norm_eq_abs]
  have hinner (x : ℝ) : (∫ y : ℝ, (x+y)^2 ∂ν) = x^2+1/16 := by
    simp_rw [show ∀ y : ℝ, (x+y)^2 = (x^2+(2*x)*y)+y^2 by intro y; ring]
    have ht : Integrable (fun y : ℝ => (2*x)*y) ν := hs1.const_mul _
    have ha : Integrable (fun y : ℝ => x^2+(2*x)*y) ν := (integrable_const _).add ht
    rw [integral_add ha hs,integral_add (integrable_const _) ht,integral_const_mul,hm1,hm2]
    simp
  have hc := varianceClock_unit_pow_integrable 2
  rw [physicalConvolvedTimeLaw_one_eq_convolution] at hc ⊢
  rw [integral_conv hc]
  change (∫ x : ℝ, (∫ y : ℝ, (x+y)^2 ∂ν) ∂γ)=3/16
  simp_rw [hinner]
  rw [integral_add hgi (integrable_const _),hg]
  norm_num

/-- Finite and continuous probabilities agree on every cubic, without
assuming a precomputed numerical moment certificate. -/
theorem varianceClock_cubic_exact (a b c d : ℝ) :
    let P := fun u : ℝ => a+b*u+c*u^2+d*u^3
    (P varianceClockRadius + P (-varianceClockRadius))/2 =
      ∫ u, P u ∂physicalConvolvedTimeLaw 1 := by
  letI : IsProbabilityMeasure (physicalConvolvedTimeLaw 1) := physicalConvolvedTimeLaw_probability (by norm_num)
  have h1 : Integrable (fun u : ℝ => u) (physicalConvolvedTimeLaw 1) := by simpa using varianceClock_unit_pow_integrable 1
  have h2 := varianceClock_unit_pow_integrable 2
  have h3 := varianceClock_unit_pow_integrable 3
  have hA : Integrable (fun u : ℝ => a+b*u) (physicalConvolvedTimeLaw 1) := (integrable_const _).add (h1.const_mul _)
  have hB : Integrable (fun u : ℝ => a+b*u+c*u^2) (physicalConvolvedTimeLaw 1) := hA.add (h2.const_mul _)
  dsimp only
  rw [integral_add hB (h3.const_mul _), integral_add hA (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _)]
  rw [integral_const_mul b (fun u : ℝ => u)]
  simp only [integral_const_mul,varianceClock_unit_mean,varianceClock_unit_second,
    varianceClock_unit_third,mul_zero,add_zero]
  have hmass : (∫ _ : ℝ, a ∂physicalConvolvedTimeLaw 1) = a := integral_const _
    |>.trans (by simp)
  rw [hmass]
  linear_combination c * varianceClockRadius_sq

end QuantumAlgorithmResearch.GibbsParentHamiltonian

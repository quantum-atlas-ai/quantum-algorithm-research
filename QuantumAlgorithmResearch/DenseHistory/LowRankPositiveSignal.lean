import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
Scalar bounds for the static positive rank-one hard family. The physical
matrix-integral identity is provided separately. On T>=4 and
0<eps<=1/64, the internally chosen field separates the two cumulative
signals by at least 6 eps while keeping their terminal values and Gamma
bounded. A common exp(-t) running cost retains the separation and supplies
a uniform positive cumulative lower bound after time one. No answer,
trajectory, query or estimator-success law is an input to these bounds.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.DenseHistory.LowRankPositiveSignal

open MeasureTheory
open scoped Interval

def alpha (T : ℝ) : ℝ := Real.sqrt (1-1/T)

def beta (T : ℝ) : ℝ := 1/Real.sqrt T

def hardField (T eps : ℝ) : ℝ := 16*eps/(T*Real.sqrt T)

def probability (T h t : ℝ) : ℝ :=
  (alpha T*Real.sin (h*t)+beta T*Real.cos (h*t))^2

def cumulative (T h s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, probability T h t

def integral (T h : ℝ) : ℝ := cumulative T h T

def knownOffset (s : ℝ) : ℝ := 1-Real.exp (-s)

def forcedCumulative (T h s : ℝ) : ℝ := cumulative T h s+knownOffset s

def forcedIntegral (T h : ℝ) : ℝ := forcedCumulative T h T

/-! The following statements concern only the actual nine scalar definitions
above. No physical action, oracle, or integral-success law is an input. -/

theorem alpha_nonneg (T : ℝ) : 0 ≤ alpha T := Real.sqrt_nonneg _

theorem beta_nonneg (T : ℝ) : 0 ≤ beta T := by
  exact div_nonneg (by norm_num) (Real.sqrt_nonneg T)

theorem beta_pos (T : ℝ) (hT : 0 < T) : 0 < beta T := by
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr hT)

theorem beta_sq (T : ℝ) (hT : 0 < T) : (beta T)^2=1/T := by
  simp only [beta,div_pow,one_pow,Real.sq_sqrt hT.le]

theorem alpha_sq (T : ℝ) (hT : 4 ≤ T) : (alpha T)^2=1-1/T := by
  have hTp : 0 < T := by linarith
  apply Real.sq_sqrt
  exact sub_nonneg.mpr ((div_le_one hTp).mpr (by linarith))

theorem circle (T : ℝ) (hT : 4 ≤ T) : (alpha T)^2+(beta T)^2=1 := by
  rw [alpha_sq T hT,beta_sq T (by linarith)]
  ring

theorem alpha_bounds (T : ℝ) (hT : 4 ≤ T) :
    (3:ℝ)/4 ≤ alpha T ∧ alpha T ≤ 1 := by
  have hTp : 0 < T := by linarith
  have hr : (1:ℝ)/T ≤ 1/4 := by
    apply (div_le_div_iff₀ hTp (by norm_num : (0:ℝ) < 4)).mpr
    linarith
  constructor
  · change (3:ℝ)/4 ≤ Real.sqrt (1-1/T)
    apply Real.le_sqrt_of_sq_le
    nlinarith
  · change Real.sqrt (1-1/T) ≤ 1
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · have hp : 0 ≤ (1:ℝ)/T := le_of_lt (one_div_pos.mpr hTp)
      nlinarith

theorem beta_mul_horizon (T : ℝ) (hT : 0 < T) :
    beta T*T=Real.sqrt T := by
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  calc
    beta T*T=(1/Real.sqrt T)*(Real.sqrt T)^2 := by
      simp only [beta,Real.sq_sqrt hT.le]
    _ = Real.sqrt T := by field_simp [ne_of_gt hr]

theorem hardField_mul_horizon (T eps : ℝ) (hT : 0 < T) :
    hardField T eps*T=16*eps/Real.sqrt T := by
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  unfold hardField
  field_simp [ne_of_gt hT,ne_of_gt hr]

theorem hard_scale (T eps : ℝ) (hT : 0 < T) :
    beta T*hardField T eps*T^2=16*eps := by
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  calc
    beta T*hardField T eps*T^2=(hardField T eps*T)*(beta T*T) := by ring
    _ = (16*eps/Real.sqrt T)*Real.sqrt T := by
      rw [hardField_mul_horizon T eps hT,beta_mul_horizon T hT]
    _ = 16*eps := by field_simp [ne_of_gt hr]

theorem hard_square_scale (T eps : ℝ) (hT : 0 < T) :
    (hardField T eps)^2*T^3=256*eps^2 := by
  calc
    (hardField T eps)^2*T^3=(hardField T eps*T)^2*T := by ring
    _ = (16*eps/Real.sqrt T)^2*T := by rw [hardField_mul_horizon T eps hT]
    _ = 256*eps^2 := by
      rw [div_pow,Real.sq_sqrt hT.le]
      field_simp [ne_of_gt hT]
      ring

theorem hard_domain (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    0 < hardField T eps ∧ hardField T eps ≤ 1/32 := by
  have hTp : 0 < T := by linarith
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTp
  have hr2 : (2:ℝ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hd : (8:ℝ) ≤ T*Real.sqrt T := by
    calc
      (8:ℝ)=4*2 := by norm_num
      _ ≤ T*Real.sqrt T := mul_le_mul hT hr2 (by norm_num) (by linarith)
  constructor
  · unfold hardField
    positivity
  · unfold hardField
    apply (div_le_iff₀ (mul_pos hTp hr)).mpr
    nlinarith

theorem hard_angle (T eps : ℝ) (hT : 4 ≤ T) (heps1 : eps ≤ 1/64) :
    2*(hardField T eps*T) ≤ 1/4 := by
  have hTp : 0 < T := by linarith
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTp
  have hr2 : (2:ℝ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : 16*eps/Real.sqrt T ≤ (1:ℝ)/8 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  rw [hardField_mul_horizon T eps hTp]
  linarith

theorem probability_continuous (T h : ℝ) : Continuous (probability T h) := by
  unfold probability
  fun_prop

theorem probability_nonneg (T h t : ℝ) : 0 ≤ probability T h t := sq_nonneg _

theorem probability_decomposition (T h t : ℝ) :
    probability T h t=(beta T)^2+
      ((alpha T)^2-(beta T)^2)*(Real.sin (h*t))^2+
      alpha T*beta T*Real.sin (2*(h*t)) := by
  have hc := congrArg (fun x : ℝ => (beta T)^2*x) (Real.sin_sq_add_cos_sq (h*t))
  unfold probability
  rw [Real.sin_two_mul]
  nlinarith [hc]

private theorem half_le_sin (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x/2 ≤ Real.sin x := by
  by_cases hx : x=0
  · subst x
    simp
  · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hx2 : x^2 ≤ 1 := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hx3 : x^3 ≤ x := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx2)]
    have hs := Real.sin_gt_sub_cube hxp
    linarith

theorem probability_lower (T h t : ℝ) (hT : 4 ≤ T)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hangle : 2*(h*t) ≤ 1) :
    (beta T)^2+(alpha T*beta T*h)*t ≤ probability T h t := by
  have hTp : 0 < T := by linarith
  have hr : (1:ℝ)/T ≤ 1/4 := by
    apply (div_le_div_iff₀ hTp (by norm_num : (0:ℝ) < 4)).mpr
    linarith
  have hc : 0 ≤ (alpha T)^2-(beta T)^2 := by
    rw [alpha_sq T hT,beta_sq T hTp]
    linarith
  have hs : h*t ≤ Real.sin (2*(h*t)) := by
    have hb := half_le_sin (2*(h*t)) (by positivity) hangle
    linarith
  have hab : 0 ≤ alpha T*beta T := mul_nonneg (alpha_nonneg T) (beta_nonneg T)
  have hm := mul_le_mul_of_nonneg_left hs hab
  have hn := mul_nonneg hc (sq_nonneg (Real.sin (h*t)))
  rw [probability_decomposition]
  nlinarith

theorem probability_upper (T h t : ℝ) (hT : 4 ≤ T)
    (hh : 0 ≤ h) (ht : 0 ≤ t) :
    probability T h t ≤ (beta T)^2+h^2*t^2+(2*alpha T*beta T*h)*t := by
  have hc : (alpha T)^2-(beta T)^2 ≤ 1 := by
    have he := circle T hT
    nlinarith [sq_nonneg (beta T)]
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.sin (h*t)))
  have hsin := Real.sin_sq_le_sq (x := h*t)
  have hs := Real.sin_le (show 0 ≤ 2*(h*t) by positivity)
  have hab : 0 ≤ alpha T*beta T := mul_nonneg (alpha_nonneg T) (beta_nonneg T)
  have hcross := mul_le_mul_of_nonneg_left hs hab
  rw [probability_decomposition]
  nlinarith

private theorem integral_affine (A B T : ℝ) :
    (∫ t in (0:ℝ)..T, A+B*t)=T*A+B*T^2/2 := by
  have hA : IntervalIntegrable (fun _ : ℝ => A) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hB : IntervalIntegrable (fun t : ℝ => B*t) volume 0 T :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add hA hB,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id]
  simp only [sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),smul_eq_mul]
  ring

private theorem integral_quadratic (A B C T : ℝ) :
    (∫ t in (0:ℝ)..T, A+B*t^2+C*t)=T*A+B*T^3/3+C*T^2/2 := by
  have hA : IntervalIntegrable (fun _ : ℝ => A) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hB : IntervalIntegrable (fun t : ℝ => B*t^2) volume 0 T :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 T
  have hC : IntervalIntegrable (fun t : ℝ => C*t) volume 0 T :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add (hA.add hB) hC,intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_id]
  norm_num
  ring

theorem cumulative_zero (T s : ℝ) : cumulative T 0 s=s*(beta T)^2 := by
  simp only [cumulative,probability,zero_mul,Real.sin_zero,Real.cos_zero,mul_zero,
    mul_one,zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem zero_integral (T : ℝ) (hT : 4 ≤ T) : integral T 0=1 := by
  have hTp : 0 < T := by linarith
  rw [integral,cumulative_zero,beta_sq T hTp]
  field_simp [ne_of_gt hTp]

theorem integral_lower (T h : ℝ) (hT : 4 ≤ T) (hh : 0 ≤ h)
    (hangle : 2*(h*T) ≤ 1) :
    1+alpha T*beta T*h*T^2/2 ≤ integral T h := by
  have hTp : 0 < T := by linarith
  have hpoly : (∫ t in (0:ℝ)..T, (beta T)^2+(alpha T*beta T*h)*t)=
      1+alpha T*beta T*h*T^2/2 := by
    rw [integral_affine,beta_sq T hTp]
    field_simp [ne_of_gt hTp]
  have hfi : IntervalIntegrable
      (fun t : ℝ => (beta T)^2+(alpha T*beta T*h)*t) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hm := intervalIntegral.integral_mono_on hTp.le hfi
    ((probability_continuous T h).intervalIntegrable 0 T) (fun t ht => by
      have hp : 2*(h*t) ≤ 1 := by
        have hhT := mul_le_mul_of_nonneg_left ht.2 hh
        nlinarith
      exact probability_lower T h t hT hh ht.1 hp)
  rw [hpoly] at hm
  exact hm

theorem integral_upper (T h : ℝ) (hT : 4 ≤ T) (hh : 0 ≤ h) :
    integral T h ≤ 1+h^2*T^3/3+alpha T*beta T*h*T^2 := by
  have hTp : 0 < T := by linarith
  have hpoly : (∫ t in (0:ℝ)..T,
      (beta T)^2+h^2*t^2+(2*alpha T*beta T*h)*t)=
      1+h^2*T^3/3+alpha T*beta T*h*T^2 := by
    rw [integral_quadratic,beta_sq T hTp]
    field_simp [ne_of_gt hTp]
  have hfi : IntervalIntegrable
      (fun t : ℝ => (beta T)^2+h^2*t^2+(2*alpha T*beta T*h)*t) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hm := intervalIntegral.integral_mono_on hTp.le
    ((probability_continuous T h).intervalIntegrable 0 T) hfi
      (fun t ht => probability_upper T h t hT hh ht.1)
  rw [hpoly] at hm
  exact hm

theorem hard_separation (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    6*eps ≤ integral T (hardField T eps)-1 := by
  have hTp : 0 < T := by linarith
  have hd := hard_domain T eps hT heps heps1
  have ha := (alpha_bounds T hT).1
  have hl := integral_lower T (hardField T eps) hT hd.1.le
    ((hard_angle T eps hT heps1).trans (by norm_num))
  have hc : alpha T*beta T*hardField T eps*T^2/2=8*alpha T*eps := by
    calc
      _ = alpha T*(beta T*hardField T eps*T^2)/2 := by ring
      _ = _ := by rw [hard_scale T eps hTp]; ring
  rw [hc] at hl
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) heps.le]

theorem hard_bounded (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    1 ≤ integral T (hardField T eps) ∧ integral T (hardField T eps) ≤ 61/48 := by
  have hTp : 0 < T := by linarith
  have hd := hard_domain T eps hT heps heps1
  have hs := hard_separation T eps hT heps heps1
  have hu := integral_upper T (hardField T eps) hT hd.1.le
  have ha := (alpha_bounds T hT).2
  have hc : alpha T*beta T*hardField T eps*T^2 ≤ 16*eps := by
    calc
      _ = alpha T*(beta T*hardField T eps*T^2) := by ring
      _ = alpha T*(16*eps) := by rw [hard_scale T eps hTp]
      _ ≤ 16*eps := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) heps.le]
  rw [hard_square_scale T eps hTp] at hu
  constructor
  · linarith
  · nlinarith [mul_nonneg heps.le (sub_nonneg.mpr heps1)]

theorem cumulative_nonneg (T h s : ℝ) (hs : 0 ≤ s) : 0 ≤ cumulative T h s :=
  intervalIntegral.integral_nonneg_of_forall hs (probability_nonneg T h)

theorem cumulative_monotone (T h : ℝ) : Monotone (cumulative T h) := by
  intro s t hst
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((probability_continuous T h).intervalIntegrable 0 s)
    ((probability_continuous T h).intervalIntegrable s t)
  have hn : 0 ≤ ∫ x in s..t, probability T h x :=
    intervalIntegral.integral_nonneg_of_forall hst (probability_nonneg T h)
  change (∫ x in (0 : ℝ)..s, probability T h x) ≤
    ∫ x in (0 : ℝ)..t, probability T h x
  linarith

theorem forcedCumulative_monotone (T h : ℝ) : Monotone (forcedCumulative T h) := by
  intro s t hst
  have he : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  change cumulative T h s+knownOffset s ≤ cumulative T h t+knownOffset t
  apply add_le_add (cumulative_monotone T h hst)
  unfold knownOffset
  linarith

theorem knownOffset_integral (s : ℝ) :
    knownOffset s=∫ t in (0:ℝ)..s, Real.exp (-t) := by
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  simp [knownOffset]

/-- The forcing is integrated as part of the actual running cost. -/
theorem forcedCumulative_eq_integral (T h s : ℝ) :
    forcedCumulative T h s=
      ∫ t in (0:ℝ)..s, (probability T h t+Real.exp (-t)) := by
  have hf : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 s :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 s
  rw [intervalIntegral.integral_add
    ((probability_continuous T h).intervalIntegrable 0 s)
    hf]
  exact congrArg (fun x => cumulative T h s+x) (knownOffset_integral s)

theorem forcing_square (t : ℝ) :
    (2:ℝ)/2*(Real.exp (-t/2))^2=Real.exp (-t) := by
  calc
    (2:ℝ)/2*(Real.exp (-t/2))^2=Real.exp (-t/2)*Real.exp (-t/2) := by
      norm_num [pow_two]
    _ = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Exactly mu=2 and u(t)=exp(-t/2), not an added initial offset. -/
theorem forcedCumulative_eq_running_cost (T h s : ℝ) :
    forcedCumulative T h s=
      ∫ t in (0:ℝ)..s, (probability T h t+(2:ℝ)/2*(Real.exp (-t/2))^2) := by
  rw [forcedCumulative_eq_integral]
  apply intervalIntegral.integral_congr
  intro t _
  change probability T h t+Real.exp (-t)=
    probability T h t+(2:ℝ)/2*(Real.exp (-t/2))^2
  rw [forcing_square]

theorem knownOffset_lower (s : ℝ) (hs : 1 ≤ s) : (1:ℝ)/2 ≤ knownOffset s := by
  have he : (2:ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hm : Real.exp s*Real.exp (-s)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos (-s)).le
  unfold knownOffset
  nlinarith

theorem knownOffset_upper (s : ℝ) : knownOffset s ≤ 1 := by
  unfold knownOffset
  linarith [Real.exp_pos (-s)]

/-- The positive lower bound is uniform in horizon, field, and stop s≥1. -/
theorem forced_uniform_lower (T h s : ℝ) (hs : 1 ≤ s) :
    (1:ℝ)/2 ≤ forcedCumulative T h s := by
  have hc := cumulative_nonneg T h s (by linarith)
  have ho := knownOffset_lower s hs
  unfold forcedCumulative
  linarith

theorem forced_zero_integral (T : ℝ) (hT : 4 ≤ T) :
    forcedIntegral T 0=2-Real.exp (-T) := by
  unfold forcedIntegral forcedCumulative
  change integral T 0+knownOffset T=2-Real.exp (-T)
  rw [zero_integral T hT]
  unfold knownOffset
  ring

theorem forced_hard_separation (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    6*eps ≤ forcedIntegral T (hardField T eps)-forcedIntegral T 0 := by
  have hh := hard_separation T eps hT heps heps1
  unfold forcedIntegral forcedCumulative
  change 6*eps ≤ integral T (hardField T eps)+knownOffset T-
    (integral T 0+knownOffset T)
  rw [zero_integral T hT]
  linarith

theorem forced_hard_bounded (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    (3:ℝ)/2 ≤ forcedIntegral T (hardField T eps) ∧
      forcedIntegral T (hardField T eps) ≤ 7/3 := by
  have hj := hard_bounded T eps hT heps heps1
  have ho := knownOffset_lower T (by linarith)
  have hu := knownOffset_upper T
  unfold forcedIntegral forcedCumulative
  change (3:ℝ)/2 ≤ integral T (hardField T eps)+knownOffset T ∧
    integral T (hardField T eps)+knownOffset T ≤ 7/3
  constructor <;> linarith

theorem forced_zero_bounded (T : ℝ) (hT : 4 ≤ T) :
    (3:ℝ)/2 ≤ forcedIntegral T 0 ∧ forcedIntegral T 0 ≤ 7/3 := by
  have ho := knownOffset_lower T (by linarith)
  have hu := knownOffset_upper T
  unfold forcedIntegral forcedCumulative
  change (3:ℝ)/2 ≤ integral T 0+knownOffset T ∧ integral T 0+knownOffset T ≤ 7/3
  rw [zero_integral T hT]
  constructor <;> linarith

theorem hard_gamma_upper (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    ((integral T (hardField T eps))^2+1)/integral T (hardField T eps) ≤ 7/3 := by
  have hj := hard_bounded T eps hT heps heps1
  have hp : 0 < integral T (hardField T eps) := by linarith
  apply (div_le_iff₀ hp).mpr
  have hq := mul_le_mul_of_nonneg_right (show integral T (hardField T eps) ≤ 4/3 by linarith) hp.le
  nlinarith

theorem forced_hard_gamma_upper (T eps : ℝ) (hT : 4 ≤ T)
    (heps : 0 < eps) (heps1 : eps ≤ 1/64) :
    ((forcedIntegral T (hardField T eps))^2+1)/forcedIntegral T (hardField T eps) ≤ 3 := by
  have hj := forced_hard_bounded T eps hT heps heps1
  have hp : 0 < forcedIntegral T (hardField T eps) := by linarith
  apply (div_le_iff₀ hp).mpr
  have hq := mul_le_mul_of_nonneg_right hj.2 hp.le
  nlinarith

end QuantumAlgorithmResearch.DenseHistory.LowRankPositiveSignal

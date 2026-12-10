module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGauge
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Fourier estimates on the actual periodic slices
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped ENNReal

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem period_lt : (-(1/2 : ℝ)) < 1/2 := by norm_num
private theorem period_length : (1/2 : ℝ) - -(1/2) = 1 := by norm_num

private noncomputable def fourierMultiplier (n : ℤ) : ℂ := 2*Real.pi*Complex.I*n

private theorem fourier_integral {f : ℝ → ℂ} (n : ℤ) :
    fourierCoeffOn period_lt f n =
      ∫ x, fourier (-n) (x : AddCircle (1 : ℝ))*f x ∂cellMeasure := by
  simp only [fourierCoeffOn_eq_integral,fourier_coe_apply,period_length,div_one,one_smul,smul_eq_mul,
    Complex.ofReal_one,intervalIntegral.integral_of_le period_lt.le,cellMeasure]

private theorem fourier_periodic_derivative (u : PeriodicLineField ℂ) (n : ℤ) :
    fourierCoeffOn period_lt u.derivative n =
      fourierMultiplier n * fourierCoeffOn period_lt u.value n := by
  let e : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (1 : ℝ))
  let m := fourierMultiplier n
  let f := fun x => e x*u.value x
  let d := fun x => e x*u.derivative x-m*(e x*u.value x)
  have hde (x : ℝ) : HasDerivAt e (-m*e x) x := by
    simpa only [e,m,fourierMultiplier,Complex.ofReal_one,div_one,neg_mul] using
      hasDerivAt_fourier_neg (1 : ℝ) n x
  have heC : Continuous e := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have heAC : AbsolutelyContinuousOnInterval e (-(1/2 : ℝ)) (1/2) := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    have h : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have H : ContDiff ℝ 1 e := by
      unfold e
      simp only [fourier_coe_apply]
      fun_prop
    exact H.contDiffOn
  have ef (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _
  have hh := memLp_top_of_bound (μ := cellMeasure) heC.aestronglyMeasurable 1
    (ae_of_all _ fun x => (ef x).le)
  have hmem : MemLp d 2 cellMeasure :=
    (hh.mul u.derivativeL2).sub ((hh.mul u.valueL2).const_mul m)
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hI : IntervalIntegrable d volume (-(1/2 : ℝ)) (1/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le period_lt.le).2 (hmem.integrable (by norm_num))
  have hF : AbsolutelyContinuousOnInterval f (-(1/2 : ℝ)) (1/2) := heAC.smul u.complex_ac
  have hae : ∀ᵐ x ∂cellMeasure, HasDerivAt f (d x) x := by
    filter_upwards [u.ae_hasDerivAt] with x h
    convert (hde x).mul h using 1
    unfold d
    ring
  have hc := complex_cell_primitive f d hF hI hae (x := 1/2) ⟨period_lt.le,le_refl _⟩
  have heq : e (1/2) = e (-(1/2)) := by
    exact congrArg (fourier (-n)) (show ((1/2 : ℝ) : AddCircle (1 : ℝ)) =
        ((-(1/2 : ℝ)) : AddCircle (1 : ℝ)) by
      have h := AddCircle.coe_add_period (1 : ℝ) (-(1/2 : ℝ))
      rwa [show -(1/2 : ℝ)+1 = 1/2 by norm_num] at h)
  have hfend : f (1/2) = f (-(1/2)) := by unfold f; rw [heq,u.seam]
  have hc' : (∫ t in (-(1/2 : ℝ))..(1/2), d t) = 0 := by
    rw [hfend] at hc
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  rw [intervalIntegral.integral_of_le period_lt.le,← cellMeasure] at hc'
  have hu := (hh.mul u.derivativeL2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hv := ((hh.mul u.valueL2).const_mul m).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  unfold d at hc'
  change (∫ x, (e*u.derivative) x-m*(e*u.value) x ∂cellMeasure) = 0 at hc'
  rw [integral_sub hu hv,integral_const_mul,sub_eq_zero] at hc'
  simpa only [fourier_integral,e,m,Pi.mul_apply] using hc'

private theorem fourier_norm_large (n : ℤ) (hn : n ≠ 0) : (6 : ℝ) ≤ ‖fourierMultiplier n‖ := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by
    have h' : (1 : ℤ) ≤ |n| := by
      have hn' := abs_pos.mpr hn
      omega
    exact_mod_cast h'
  unfold fourierMultiplier
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_mul, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one,Complex.norm_intCast]
  have hp := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)
  linarith only [Real.pi_gt_three,hp]

/-- Parseval gives the required periodic spectral gap on each mean-zero
physical slice, using its actual weak derivative and no smoothness assumption. -/
public theorem PeriodicLineField.poincare36 (u : PeriodicLineField ℂ)
    (hmean : (∫ x, u.value x ∂cellMeasure) = 0) :
    36 * (∫ x, ‖u.value x‖^2 ∂cellMeasure) ≤
      ∫ x, ‖u.derivative x‖^2 ∂cellMeasure := by
  have hv := hasSum_sq_fourierCoeffOn period_lt u.valueL2
  have hd := hasSum_sq_fourierCoeffOn period_lt u.derivativeL2
  simp only [period_length,inv_one,one_smul,intervalIntegral.integral_of_le period_lt.le] at hv hd
  unfold cellMeasure
  rw [← hv.tsum_eq,← hd.tsum_eq,← hv.summable.tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hv.summable.mul_left _) hd.summable
  intro n
  by_cases h : n = 0
  · subst n
    have h0 : fourierCoeffOn period_lt u.value 0 = 0 := by
      rw [fourier_integral]
      simp [hmean]
    change 36*‖fourierCoeffOn period_lt u.value 0‖^2 ≤ ‖fourierCoeffOn period_lt u.derivative 0‖^2
    rw [h0]
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      sq_nonneg ‖fourierCoeffOn period_lt u.derivative 0‖
  · rw [fourier_periodic_derivative,norm_mul,mul_pow]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) (fourier_norm_large n h) 2
    norm_num at h₁
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

/-- Recenter a periodic slice without changing its prescribed derivative. -/
public noncomputable def PeriodicLineField.center (u : PeriodicLineField ℂ) : PeriodicLineField ℂ := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let c := ∫ x, u.value x ∂cellMeasure
  refine ⟨fun x => u.value x-c,u.derivative,u.valueL2.sub (memLp_const c),u.derivativeL2,?_,?_⟩
  · intro x hx
    rw [u.primitive x hx]
    abel
  · rw [u.seam]

/-- The weighted slice estimate needed for the mean-zero cell form starts
with the full variance estimate on the unweighted periodic slice. -/
public theorem PeriodicLineField.variance_poincare36 (u : PeriodicLineField ℂ) :
    36 * (∫ x, ‖u.value x - (∫ y, u.value y ∂cellMeasure)‖^2 ∂cellMeasure) ≤
      ∫ x, ‖u.derivative x‖^2 ∂cellMeasure := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmass : cellMeasure.real univ = 1 := by
    rw [Measure.real,cellMeasure,Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
  refine u.center.poincare36 ?_
  change (∫ x, u.value x-(∫ y, u.value y ∂cellMeasure) ∂cellMeasure) = 0
  rw [integral_sub (u.valueL2.integrable (by norm_num)) (integrable_const _),
    integral_const,hmass,one_smul,sub_self]

private theorem fourier_shifted_norm (n : ℤ) (θ : ℝ) (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) :
    θ ≤ ‖fourierMultiplier n + (θ : ℂ)*Complex.I‖ := by
  have hnorm : ‖(θ : ℂ)*Complex.I‖ = θ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ]
  by_cases hn : n = 0
  · simp only [hn,fourierMultiplier,Int.cast_zero,mul_zero,zero_add,hnorm,le_rfl]
  · have ha := norm_sub_le (fourierMultiplier n + (θ : ℂ)*Complex.I) ((θ : ℂ)*Complex.I)
    rw [add_sub_cancel_right,hnorm] at ha
    linarith only [ha,fourier_norm_large n hn,ht]

/-- The small-angle magnetic derivative controls the slice mass.
The derivative present in this estimate is the field's weak derivative. -/
public theorem PeriodicLineField.magnetic_lower (u : PeriodicLineField ℂ) (θ : ℝ)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) :
    θ^2 * (∫ x, ‖u.value x‖^2 ∂cellMeasure) ≤
      ∫ x, ‖u.derivative x+(θ : ℂ)*Complex.I*u.value x‖^2 ∂cellMeasure := by
  let C := (θ : ℂ)*Complex.I
  let f := fun x => u.derivative x+C*u.value x
  have hi : MemLp f 2 cellMeasure := u.derivativeL2.add (u.valueL2.const_mul C)
  have hv := hasSum_sq_fourierCoeffOn period_lt u.valueL2
  have hd := hasSum_sq_fourierCoeffOn period_lt hi
  simp only [period_length,inv_one,one_smul,intervalIntegral.integral_of_le period_lt.le] at hv hd
  change θ^2*(∫ x, ‖u.value x‖^2 ∂cellMeasure) ≤ ∫ x, ‖f x‖^2 ∂cellMeasure
  unfold cellMeasure
  rw [← hv.tsum_eq,← hd.tsum_eq,← hv.summable.tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hv.summable.mul_left _) hd.summable
  intro n
  have hcoeff : fourierCoeffOn period_lt f n =
      (fourierMultiplier n + C)*fourierCoeffOn period_lt u.value n := by
    have : IsFiniteMeasure cellMeasure := by
      constructor
      unfold cellMeasure
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    let e := fun x : ℝ => fourier (-n) (x : AddCircle (1 : ℝ))
    have he' : Continuous e := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
    have he : MemLp e ∞ cellMeasure :=
      memLp_top_of_bound he'.aestronglyMeasurable 1 (ae_of_all _ fun x => le_of_eq (Circle.norm_coe _))
    have h1 := (he.mul u.derivativeL2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h2 := ((he.mul u.valueL2).const_mul C).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hlin : fourierCoeffOn period_lt f n =
        fourierCoeffOn period_lt u.derivative n + C*fourierCoeffOn period_lt u.value n := by
      simp only [fourier_integral]
      change (∫ x, e x*(u.derivative x+C*u.value x) ∂cellMeasure) = _
      have heq (x : ℝ) : e x*(u.derivative x+C*u.value x) =
          (e*u.derivative) x + C*(e*u.value) x := by simp only [Pi.mul_apply]; ring
      simp_rw [heq]
      rw [integral_add h1 h2,integral_const_mul]
      rfl
    rw [hlin,fourier_periodic_derivative,add_mul]
  change θ^2*‖fourierCoeffOn period_lt u.value n‖^2 ≤ ‖fourierCoeffOn period_lt f n‖^2
  rw [hcoeff,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ (fourier_shifted_norm n θ hθ ht) 2) (sq_nonneg _)

/-- The material Rayleigh problem itself obeys the same small-angle
magnetic lower bound as the slice calculation. -/
public theorem materialLowest_magneticLower {M : ℕ} (label : Option (Fin M)) (θ : ℝ)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) : θ^2 ≤ materialLowest label θ := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have : Nonempty PeriodicBlochTrial := ⟨constantBlochTrial⟩
  apply le_ciInf
  intro u
  let C := (θ : ℂ)*Complex.I
  let f := fun p : ℝ × ℝ => ‖u.tangent p.1 p.2+C*u.value p.1 p.2‖^2
  let g := fun p : ℝ × ℝ => ‖u.value p.1 p.2‖^2
  let n := fun p : ℝ × ℝ => ‖u.normal p.1 p.2‖^2
  let a := fun p : ℝ × ℝ => tangentialProfile p.2 * normalProfile label p.1
  let μ := cellMeasure.prod cellMeasure
  have hf : Integrable f μ :=
    (u.tangentL2.add (u.valueL2.const_mul C)).integrable_norm_pow (by decide)
  have hg : Integrable g μ := u.valueL2.integrable_norm_pow (by decide)
  have hn : Integrable n μ := u.normalL2.integrable_norm_pow (by decide)
  have hfg : θ^2 ≤ ∫ p, f p ∂μ := calc
    _ = θ^2*(∫ p, g p ∂μ) := by rw [show (∫ p, g p ∂μ) = 1 from u.unitMass,mul_one]
    _ ≤ _ := by
      rw [integral_prod _ hg,integral_prod _ hf,← integral_const_mul]
      apply integral_mono_ae (hg.integral_prod_left.const_mul _) hf.integral_prod_left
      filter_upwards [u.tangentSlice] with y hy
      obtain ⟨v,hv,hd⟩ := hy
      change θ^2*(∫ x, ‖u.value y x‖^2 ∂cellMeasure) ≤
        ∫ x, ‖u.tangent y x+C*u.value y x‖^2 ∂cellMeasure
      rw [← hv,← hd]
      exact v.magnetic_lower θ hθ ht
  refine hfg.trans ?_
  have hp (x : ℝ) : 1 ≤ tangentialProfile x ∧ tangentialProfile x ≤ 2 := by
    unfold tangentialProfile
    split <;> norm_num
  have hq (y : ℝ) : 1 ≤ normalProfile label y ∧ normalProfile label y ≤ 2 := by
    rcases normalProfile_binary label y with h | h <;> norm_num [h]
  have ha (p : ℝ × ℝ) : 1 ≤ a p ∧ a p ≤ 4 := by
    change 1 ≤ tangentialProfile p.2*normalProfile label p.1 ∧ _ ≤ 4
    exact ⟨one_le_mul_of_one_le_of_one_le (hp p.2).1 (hq p.1).1,
      (mul_le_mul (hp p.2).2 (hq p.1).2 (by linarith only [(hq p.1).1]) (by norm_num)).trans_eq (by norm_num)⟩
  have hm : Measurable a := by
    have hP : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
    have hQ : Measurable (normalProfile label) := by
      have strip_meas (l r : ℝ) : Measurable (strip l r) :=
        measurable_const.indicator measurableSet_Ioc
      cases label with
      | none => unfold normalProfile; fun_prop
      | some i => unfold normalProfile; fun_prop
    exact (hP.comp measurable_snd).mul (hQ.comp measurable_fst)
  change (∫ p, f p ∂μ) ≤ ∫ p, a p*(f p+n p) ∂μ
  apply integral_mono_ae hf
  · apply ((hf.add hn).const_mul 4).mono'
    · exact hm.aestronglyMeasurable.mul (hf.add hn).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      have hs : 0 ≤ f p+n p := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [(ha p).1]) hs)]
      exact mul_le_mul_of_nonneg_right (ha p).2 hs
  · exact ae_of_all _ fun p => calc
      f p ≤ f p+n p := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ a p*(f p+n p) := le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) (ha p).1

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

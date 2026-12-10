import QuantumAlgorithmResearch.DenseHistory.SincKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
/-! A compact continuous tent whose Fourier transform produces the sinc-square kernel.
Fourier transforms use Mathlib's `2π` convention; the physical angular frequency
will be converted explicitly. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Complex
open scoped Interval BigOperators FourierTransform Convolution Pointwise

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def tent (x : ℝ) : ℂ := (max (1-|x|) 0 : ℝ)

theorem tent_continuous : Continuous tent := by unfold tent; fun_prop

theorem tent_eq_zero (x : ℝ) (hx : 1 ≤ |x|) : tent x = 0 := by
  simp [tent, max_eq_right (by linarith : 1-|x| ≤ 0)]

theorem tent_support : Function.support tent ⊆ Ioo (-1 : ℝ) 1 := by
  intro x hx
  have h : |x| < 1 := by
    by_contra h
    exact hx (tent_eq_zero x (le_of_not_gt h))
  exact abs_lt.mp h

theorem tent_compact : HasCompactSupport tent := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro x hx
  apply tent_eq_zero
  by_contra h
  exact hx ⟨le_of_lt (abs_lt.mp (lt_of_not_ge h)).1, le_of_lt (abs_lt.mp (lt_of_not_ge h)).2⟩

theorem tent_integrable : Integrable tent := tent_continuous.integrable_of_hasCompactSupport tent_compact

private def affineExpPrimitive (z c : ℂ) (x : ℝ) : ℂ :=
  (((x : ℂ)+c)/z-1/z^2)*Complex.exp (z*x)

private theorem affineExpPrimitive_deriv (z c : ℂ) (hz : z ≠ 0) (x : ℝ) :
    HasDerivAt (affineExpPrimitive z c) (((x : ℂ)+c)*Complex.exp (z*x)) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
  have he := (Complex.hasDerivAt_exp (z*x)).comp x (hx.const_mul z)
  convert (((hx.add_const c).div_const z).sub_const (1/z^2)).mul he using 1
  · rfl
  · dsimp [affineExpPrimitive, Function.comp_def]
    field_simp [hz]
    ring

private theorem integral_affine_exp (z c : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    (∫ x in a..b, ((x : ℂ)+c)*Complex.exp (z*x)) =
      affineExpPrimitive z c b-affineExpPrimitive z c a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => affineExpPrimitive_deriv z c hz x)
    ((by fun_prop : Continuous (fun x : ℝ => ((x : ℂ)+c)*Complex.exp (z*x))).intervalIntegrable a b)

private theorem tent_exp_integral (z : ℂ) (hz : z ≠ 0) :
    (∫ x : ℝ, Complex.exp (z*x)*tent x) = (Complex.exp z+Complex.exp (-z)-2)/z^2 := by
  have hc : Continuous (fun x : ℝ => Complex.exp (z*x)*tent x) := by
    exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (z*x))).mul tent_continuous
  have hsup : (∫ x in Icc (-1 : ℝ) 1, Complex.exp (z*x)*tent x) =
      ∫ x : ℝ, Complex.exp (z*x)*tent x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have ht : tent x = 0 := by
        apply tent_eq_zero
        by_contra h
        exact hx ⟨le_of_lt (abs_lt.mp (lt_of_not_ge h)).1, le_of_lt (abs_lt.mp (lt_of_not_ge h)).2⟩
      rw [ht, mul_zero])
  rw [← hsup, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  have hleft : (∫ x in (-1 : ℝ)..0, Complex.exp (z*x)*tent x) =
      ∫ x in (-1 : ℝ)..0, ((x : ℂ)+1)*Complex.exp (z*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [tent, abs_of_nonpos hx.2, max_eq_left (by linarith [hx.1] : 0 ≤ 1-(-x))]
    push_cast
    ring
  have hright : (∫ x in (0 : ℝ)..1, Complex.exp (z*x)*tent x) =
      -(∫ x in (0 : ℝ)..1, ((x : ℂ)+(-1))*Complex.exp (z*x)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [tent, abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2] : 0 ≤ 1-x)]
    push_cast
    ring
  rw [hleft, hright, integral_affine_exp z 1 hz, integral_affine_exp z (-1) hz]
  simp [affineExpPrimitive]
  ring

private theorem tent_angular_ne_zero (u : ℝ) (hu : u ≠ 0) :
    (∫ x : ℝ, Complex.exp (((2*u : ℝ) : ℂ)*Complex.I*x)*tent x) = (Real.sinc u : ℂ)^2 := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [tent_exp_integral _ (mul_ne_zero (by exact_mod_cast mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hu)
    Complex.I_ne_zero), Real.sinc_of_ne_zero hu]
  push_cast
  rw [show -(2*(u : ℂ)*Complex.I) = (-((2 : ℂ)*u))*Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.cos_two_mul_eq_one_sub]
  rw [← Complex.ofReal_sin]
  field_simp
  simp [Complex.I_sq]
  ring

/-- The base transform, including zero frequency, in Mathlib's negative-sign `2π` convention. -/
theorem fourier_tent : 𝓕 tent = fun ξ : ℝ => (Real.sinc (Real.pi*ξ) : ℂ)^2 := by
  have hf : Continuous (𝓕 tent) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ tent_integrable
  have hg : Continuous (fun ξ : ℝ => (Real.sinc (Real.pi*ξ) : ℂ)^2) := by
    exact (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (by fun_prop))).pow 2
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg
  intro ξ hξ
  have hξ0 : ξ ≠ 0 := hξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  convert tent_angular_ne_zero (-(Real.pi*ξ)) (neg_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hξ0)) using 1
  · apply integral_congr_ae
    filter_upwards [] with x
    congr 2
    push_cast
    ring
  · rw [Real.sinc_neg]

/-- `tentIterate n` has `n+1` tent factors; the zero index is an ordinary integrable tent. -/
def tentIterate : ℕ → ℝ → ℂ
  | 0 => tent
  | n+1 => tentIterate n ⋆[ContinuousLinearMap.mul ℂ ℂ] tent

theorem tentIterate_properties (n : ℕ) :
    Continuous (tentIterate n) ∧ HasCompactSupport (tentIterate n) ∧ Integrable (tentIterate n) := by
  induction n with
  | zero => exact ⟨tent_continuous, tent_compact, tent_integrable⟩
  | succ n ih =>
      exact ⟨tent_compact.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
        ih.2.2.locallyIntegrable tent_continuous,
        ih.2.1.convolution (ContinuousLinearMap.mul ℂ ℂ) tent_compact,
        ih.2.2.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) tent_integrable⟩

/-- Pointwise open support retains vanishing at the eventual cutoff endpoints. -/
theorem tentIterate_support (n : ℕ) :
    Function.support (tentIterate n) ⊆ Ioo (-(n+1 : ℝ)) (n+1 : ℝ) := by
  induction n with
  | zero => simpa [tentIterate] using tent_support
  | succ n ih =>
      intro x hx
      have h := support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ) hx
      rcases h with ⟨u, hu, v, hv, rfl⟩
      have hu' := ih hu
      have hv' := tent_support hv
      simp only [mem_Ioo, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]

theorem fourier_tentIterate (n : ℕ) :
    𝓕 (tentIterate n) = fun ξ : ℝ => (Real.sinc (Real.pi*ξ) : ℂ)^(2*(n+1)) := by
  induction n with
  | zero => simpa [tentIterate] using fourier_tent
  | succ n ih =>
      funext ξ
      rw [tentIterate, Real.fourier_mul_convolution_eq
        (tentIterate_properties n).2.2 tent_integrable ξ,
        ih, fourier_tent]
      dsimp only
      rw [← pow_add]
      congr 1

theorem fourier_tentIterate_integrable (n : ℕ) : Integrable (𝓕 (tentIterate n)) := by
  rw [fourier_tentIterate]
  have h : Integrable (fun x : ℝ => (sincPower (n+1) (Real.pi*x) : ℂ)) :=
    ((sincPower_integrable (n+1) (by omega)).comp_mul_left' Real.pi_ne_zero).ofReal
  simpa only [sincPower, Complex.ofReal_pow] using h

/-- Angular-frequency transform of the unscaled sinc power, with every factor of `π` explicit. -/
theorem sincPower_angular (m : ℕ) (hm : 1 ≤ m) (ω : ℝ) :
    (∫ u : ℝ, Complex.exp (((ω*u : ℝ) : ℂ)*Complex.I)*(sincPower m u : ℂ)) =
      (Real.pi : ℂ)*tentIterate (m-1) (ω/2) := by
  have hindex : m-1+1 = m := by omega
  have hinv := congrFun ((tentIterate_properties (m-1)).1.fourierInv_fourier_eq
    (tentIterate_properties (m-1)).2.2 (fourier_tentIterate_integrable (m-1))) (ω/2)
  rw [fourier_tentIterate, hindex, Real.fourierInv_eq'] at hinv
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul] at hinv
  let F := fun u : ℝ => Complex.exp (((ω*u : ℝ) : ℂ)*Complex.I)*(sincPower m u : ℂ)
  have hscale := Measure.integral_comp_mul_left F Real.pi
  rw [abs_of_pos (inv_pos.mpr Real.pi_pos), Complex.real_smul] at hscale
  have hint : (∫ x : ℝ, Complex.exp (((2*Real.pi*((ω/2)*x) : ℝ) : ℂ)*Complex.I)*
      (Real.sinc (Real.pi*x) : ℂ)^(2*m)) = ∫ x : ℝ, F (Real.pi*x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [F, sincPower]
    push_cast
    congr 2
    ring
  rw [hint, hscale] at hinv
  change (∫ u : ℝ, F u) = (Real.pi : ℂ)*tentIterate (m-1) (ω/2)
  rw [← hinv]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The scalar angular transform of exactly the scaled kernel used in the physical clock. -/
theorem scaledSincKernel_angular (m : ℕ) (hm : 1 ≤ m) (γ S ω : ℝ) (hS : 0 < S) :
    (∫ s : ℝ, (scaledSincKernel m γ S s : ℂ)*Complex.exp (((ω*s : ℝ) : ℂ)*Complex.I)) =
      ((γ*Real.pi/4 : ℝ) : ℂ)*tentIterate (m-1) (S*ω/4) := by
  let F := fun u : ℝ => Complex.exp ((((S*ω/2)*u : ℝ) : ℂ)*Complex.I)*(sincPower m u : ℂ)
  have heq : (fun s : ℝ => (scaledSincKernel m γ S s : ℂ)*Complex.exp (((ω*s : ℝ) : ℂ)*Complex.I)) =
      fun s => ((γ/(2*S) : ℝ) : ℂ)*F ((2/S)*s) := by
    funext s
    dsimp [scaledSincKernel, F]
    have ht : (S*ω/2)*((2/S)*s) = ω*s := by field_simp
    rw [ht]
    have hu : 2*s/S = (2/S)*s := by ring
    rw [hu]
    push_cast
    ring
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (div_pos (by norm_num) hS)), Complex.real_smul]
  rw [show (∫ u : ℝ, F u) = (Real.pi : ℂ)*tentIterate (m-1) ((S*ω/2)/2) from
    sincPower_angular m hm (S*ω/2), show (S*ω/2)/2 = S*ω/4 by ring]
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS)
  push_cast
  field_simp
  ring

/-- Closed cutoff: both endpoints are zero, not merely frequencies strictly outside the band. -/
theorem scaledSincKernel_angular_zero (m : ℕ) (hm : 1 ≤ m) (γ S ω : ℝ)
    (hS : 0 < S) (hω : (4*m : ℝ)/S ≤ |ω|) :
    (∫ s : ℝ, (scaledSincKernel m γ S s : ℂ)*Complex.exp (((ω*s : ℝ) : ℂ)*Complex.I)) = 0 := by
  rw [scaledSincKernel_angular m hm γ S ω hS]
  have hzero : tentIterate (m-1) (S*ω/4) = 0 := by
    by_contra hn
    have h := tentIterate_support (m-1) hn
    have hindex : ((m-1 : ℕ) : ℝ)+1 = m := by
      exact_mod_cast (show m-1+1 = m by omega)
    rw [hindex] at h
    have ha := abs_lt.mpr h
    rw [abs_div, abs_mul, abs_of_pos hS, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ha
    have hw := (div_le_iff₀ hS).mp hω
    nlinarith
  rw [hzero, mul_zero]

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

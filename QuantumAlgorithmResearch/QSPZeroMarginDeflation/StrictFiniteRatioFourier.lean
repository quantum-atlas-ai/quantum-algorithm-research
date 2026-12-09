import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioSamples
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The actual fourth finite transform approximates the same executed ratio
DFT. This is a numerical error bound, not polynomial exactness for the ratio. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem ratio_sample_budget (b0 u b : ℕ) (hb : b=b0+2*(u+1)+5) :
    ((2:ℝ)^(2*(u+1))+6)/(2:ℝ)^b ≤ 2/(2:ℝ)^b0 := by
  have hM : 1 ≤ (2:ℝ)^(2*(u+1)) := one_le_pow₀ (by norm_num)
  have hp : 0 < (2:ℝ)^b0 := by positivity
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  rw [hb,pow_add,pow_add]
  norm_num
  have hm : (2:ℝ)^(2*(u+1))+6 ≤ 64*(2:ℝ)^(2*(u+1)) := by linarith only [hM]
  calc
    _ ≤ (64*(2:ℝ)^(2*(u+1)))*(2:ℝ)^b0 := mul_le_mul_of_nonneg_right hm hp.le
    _ = _ := by ring

/-- G514: all fourth-transform slots, including the subsequently selected ones. -/
theorem strict_finite_ratio_fourier_error (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let r := strictFiniteRatioRun d k u v input
    ∀ j : Fin (2^k), ‖gaussianScalarDecode (r.samplePrecision+k) r.fourth.values[j.val] -
      (strictRatioFFTExecutionRun (gaussianDyadicDecode input) k).coefficients j‖ ≤ 1/(2:ℝ)^(v+k) := by
  dsimp only
  let M : ℕ := 2^(2*(u+1))
  let b0 := gaussianFFTPrecision k M v
  let b := strictFiniteRatioExpPrecision k u v
  let r := strictFiniteRatioRun d k u v input
  let c := r.samplePrecision
  let f := strictFiniteRatioReference (gaussianDyadicDecode input) k
  have hb : b = b0+2*(u+1)+5 := by
    dsimp only [b,strictFiniteRatioExpPrecision,gaussianOptimizedPrecisions,b0,gaussianFFTPrecision,M]
    rw [gaussian_size_pow_add_one _ (by omega)]
    omega
  have hbc : b ≤ c := Nat.le_add_left _ _
  have hc : 1 ≤ c := by omega
  have hf (j : Fin (2^k)) : ‖f j‖ ≤ (M:ℝ) := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using
      strict_finite_ratio_reference_norm d k u (gaussianDyadicDecode input) hP j
  have he (j : Fin (2^k)) : ‖gaussianScalarDecode c r.samples[j.val]-f j‖ ≤ 2/(2:ℝ)^b0 :=
    ((strict_finite_ratio_samples_error d k u v input hfit hP j).2).trans (ratio_sample_budget b0 u b hb)
  have hd : 2/(2:ℝ)^c ≤ 2/(2:ℝ)^b0 := gaussian_round_budget_mono b0 c (by omega)
  have hn (j : Fin (2^k)) :
      ‖gaussianScalarDecode c (gaussianDyadicFFT c k (gaussianDirectTwiddles c k)
        (fun i => r.samples[i.val])).values[j.val] - (radixTwoFourier k f).1 j‖ ≤ 1/(2:ℝ)^v := by
    have h := gaussian_dyadic_fft_error c k (gaussianDirectTwiddles c k)
      (fun i => r.samples[i.val]) f M (2/(2:ℝ)^b0) hc (by positivity) (by positivity)
      hf he (fun l i => (gaussian_direct_twiddles_error c k l i).1) j
    apply h.trans
    calc
      _ ≤ (3:ℝ)^k*(2/(2:ℝ)^b0+(k:ℝ)*((M:ℝ)+1)*(2/(2:ℝ)^b0)) := by gcongr
      _ ≤ _ := gaussian_fft_precision_budget k M v
  intro j
  have h := gaussian_dyadic_normalised_fft_transport c k (gaussianDirectTwiddles c k)
    (fun i => r.samples[i.val]) f (1/(2:ℝ)^v) hn j
  have hfEq : f = (strictRatioFFTExecutionRun (gaussianDyadicDecode input) k).ratioValues :=
    strict_finite_ratio_reference_eq d k u _ hfit hP
  rw [hfEq] at h
  change ‖gaussianScalarDecode (c+k)
      (gaussianDyadicFFT c k (gaussianDirectTwiddles c k) (fun i => r.samples[i.val])).values[j.val] -
      (radixTwoNormalisedFourier k
        (strictRatioFFTExecutionRun (gaussianDyadicDecode input) k).ratioValues).1 j‖ ≤
    1/(2:ℝ)^(v+k)
  simpa only [pow_add,div_div] using h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

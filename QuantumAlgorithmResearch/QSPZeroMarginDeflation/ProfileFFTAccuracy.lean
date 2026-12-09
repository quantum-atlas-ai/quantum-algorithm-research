module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTSampling
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileLogSeries
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.AnnulusFFTError
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileInterpolation
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFloorResidual
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Uniform accuracy of the actual four-transform profile output

The finite normalized profile supplies its genuine outer factor, the analytic
logarithm on the even-budget annulus, and the derived half-spectrum grid error.
The same executed first FFT supplies the log samples, and the same executed
fourth FFT supplies the coefficients of the returned polynomial.  No exact
factor, tail, interpolation certificate or grid-error bound is an algorithm
input.  All errors retain the complete complex response; finite-bit arithmetic
and gate synthesis are not asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial
open scoped Classical BigOperators
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem profile_exp_error (x y : ℂ) (τ : ℝ)
    (_hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hx : ‖Complex.exp x‖ ≤ 1) (he : ‖y - x‖ ≤ τ) :
    ‖Complex.exp y - Complex.exp x‖ ≤ 2 * τ := by
  have he1 : ‖y - x‖ ≤ 1 := he.trans (by linarith)
  have hid : Complex.exp y - Complex.exp x =
      Complex.exp x * (Complex.exp (y - x) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    rw [show x + (y - x) = y by ring]
  rw [hid, norm_mul]
  calc
    _ ≤ 1 * (2 * ‖y - x‖) := mul_le_mul hx
      (Complex.norm_exp_sub_one_le he1) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * τ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left he (by norm_num)

/-- The complete G31 contract: the actual four-FFT coefficients and its same
finite-degree output approximate the true normalized factor uniformly on the
entire circle, with a squared-profile guarantee.  All grid errors are derived
from the supplied finite data and explicit even-annulus budget. -/
theorem positive_profile_fft_accuracy :
    ∀ (n k : ℕ) (c : Fin (n + 1) → ℝ) (α r τ : ℝ),
      (∀ i, 0 ≤ c i) → 0 < α → α ≤ 1 → 1 < r → r ≤ 2 →
      (c 0 + 2 * ∑ i : Fin (n + 1), if i.val = 0 then 0 else c i) = 1 →
      (∀ z : ℂ, ‖z‖ = 1 → α ≤ (laurentEval c z).re) →
      Real.cosh ((n : ℝ) * Real.log r) - 1 ≤ α / 2 →
      1 ≤ k → 2 * n < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
      4 * (Real.log (2 / α) + Real.pi / 2) / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ →
      ∃ R : Polynomial ℂ, R.natDegree ≤ n ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → laurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
        (∀ l : Fin (n + 1),
          ‖(profileFourierRun c k).coefficients (Fin.ofNat (2 ^ k) l.val) -
            R.coeff l.val‖ ≤ 2 * τ) ∧
        (profileFourierOutput c k).natDegree ≤ n ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(profileFourierOutput c k).eval z - R.eval z‖ ≤ 2 * (n + 1 : ℕ) * τ ∧
          |‖(profileFourierOutput c k).eval z‖ ^ 2 - (laurentEval c z).re| ≤
            (2 * (n + 1 : ℕ) * τ) * (2 + 2 * (n + 1 : ℕ) * τ)) := by
  intro n k c α r τ hc hα hαone hr hr2 hmass hcircle hbudget hk hfit hτ hτhalf hthreshold
  obtain ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hRexp⟩ :=
    positive_profile_log_series_exp n c α r hc hα hαone hr hmass hcircle hbudget
  let ω : ℂ := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let f : ℂ → ℂ := fun z => Complex.log (laurentEval c z)
  let B : ℝ := Real.log (2 / α) + Real.pi / 2
  let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
  let logSamples : Fin (2 ^ k) → ℂ :=
    fun j => ((Real.log ((profileFourierRun c k).profileSamples j).re : ℝ) : ℂ)
  let half : Fin (2 ^ k) → ℂ := (sampleHalfProjectionRun k logSamples).1
  let expSamples : Fin (2 ^ k) → ℂ := fun j => Complex.exp (half j)
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hgridNorm (j : Fin (2 ^ k)) : ‖ω ^ j.val‖ = 1 := by
    rw [norm_pow, hωnorm, one_pow]
  have hRnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ≤ 1 := by
    intro z hz
    have hFnorm : ‖laurentEval c z‖ ≤ 1 := by
      have hb := laurent_profile_norm_le_mass_mul_pow n c 1 hc le_rfl z
        (by simp [hz]) (by simp [hz])
      simpa only [hmass, one_pow, mul_one] using hb
    have hre : (laurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
    have hsq : ‖R.eval z‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact (Complex.re_le_norm _).trans hFnorm
    nlinarith [norm_nonneg (R.eval z)]
  have hlogCircle : ∀ z : ℂ, ‖z‖ = 1 →
      ((Real.log (laurentEval c z).re : ℝ) : ℂ) = f z := by
    intro z hz
    have hre : (laurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
    calc
      ((Real.log (laurentEval c z).re : ℝ) : ℂ) =
          ((Real.log (‖R.eval z‖ ^ 2) : ℝ) : ℂ) := by rw [hre]
      _ = Complex.log ((‖R.eval z‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofReal_log (sq_nonneg ‖R.eval z‖)
      _ = f z := congrArg Complex.log (hRcircle z hz).symm
  have hlogSamples : logSamples = fun j => f (ω ^ j.val) := by
    funext j
    change ((Real.log ((profileFourierRun c k).profileSamples j).re : ℝ) : ℂ) =
      f (ω ^ j.val)
    rw [profile_fourier_samples_correct n k c hfit j]
    exact hlogCircle _ (hgridNorm j)
  have ha (l : ℕ) : a (l : ℤ) = profileLogCoefficient c l :=
    (profileLogCoefficient_eq_fourierCoeff c l).symm
  have ha0 : a 0 = profileLogCoefficient c 0 := ha 0
  have houter (z : ℂ) : outerHalfSeries a z = profileLogSeries c z := by
    unfold outerHalfSeries profileLogSeries
    simp_rw [ha]
    rw [ha0]
  have hsize : ∃ q : ℕ, 2 ^ k = 2 * 2 ^ q := by
    cases k with
    | zero => omega
    | succ q =>
      refine ⟨q, ?_⟩
      rw [pow_succ]
      omega
  obtain ⟨q, hsize⟩ := hsize
  have hqpos : 0 < 2 ^ q := by positivity
  have hK : 0 < 2 ^ k / 2 := by rw [hsize]; omega
  have hNK : 2 ^ k = 2 * (2 ^ k / 2) := by rw [hsize]; omega
  have htwo : 1 ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
  have hB : 0 ≤ B := add_nonneg (Real.log_nonneg htwo)
    (div_nonneg Real.pi_pos.le (by norm_num))
  have hlog := symmetric_profile_log_analytic n c α r hc hα hαone hr hmass hcircle hbudget
  have hprojection := annulus_half_projection_error f r B k (2 ^ k / 2)
    hr hr2 hB hK hNK hlog.1 hlog.2
  have hhalfError : ∀ j : Fin (2 ^ k),
      ‖half j - profileLogSeries c (ω ^ j.val)‖ ≤ τ := by
    intro j
    have hj := hprojection j
    change ‖(sampleHalfProjectionRun k (fun l => f (ω ^ l.val))).1 j -
      outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ (2 ^ k / 2)) at hj
    rw [← hlogSamples, houter] at hj
    exact hj.trans hthreshold
  have herror : ∀ j : Fin (2 ^ k),
      ‖expSamples j - R.eval (ω ^ j.val)‖ ≤ 2 * τ := by
    intro j
    have hExpNorm : ‖Complex.exp (profileLogSeries c (ω ^ j.val))‖ ≤ 1 := by
      rw [hRexp _ (hgridNorm j).le]
      exact hRnorm _ (hgridNorm j)
    have he := profile_exp_error (profileLogSeries c (ω ^ j.val)) (half j) τ
      hτ hτhalf hExpNorm (hhalfError j)
    rw [hRexp _ (hgridNorm j).le] at he
    exact he
  have hfitn : n + 1 ≤ 2 ^ k := by omega
  have htwoτ : 0 ≤ 2 * τ := mul_nonneg (by norm_num) hτ
  have hdata := actual_dft_polynomial_grid_error n k R expSamples (2 * τ)
    htwoτ hdegree hfitn herror
  have hcoeffRun : (profileFourierRun c k).coefficients =
      (radixTwoNormalisedFourier k expSamples).1 :=
    profile_fourier_coefficients_half_projection n k c
  have hslot (l : Fin (n + 1)) : (Fin.ofNat (2 ^ k) l.val).val = l.val := by
    change l.val % (2 ^ k) = l.val
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le l.isLt hfitn)
  have hcoeff : ∀ l : Fin (n + 1),
      ‖(profileFourierRun c k).coefficients (Fin.ofNat (2 ^ k) l.val) -
        R.coeff l.val‖ ≤ 2 * τ := by
    intro l
    rw [hcoeffRun]
    simpa only [hslot] using hdata.1 (Fin.ofNat (2 ^ k) l.val)
  have houtput : profileFourierOutput c k =
      ∑ l : Fin (n + 1), C ((radixTwoNormalisedFourier k expSamples).1
        (Fin.ofNat (2 ^ k) l.val)) * X ^ l.val := by
    unfold profileFourierOutput
    rw [hcoeffRun]
  have hdegreeOut : (profileFourierOutput c k).natDegree ≤ n := by
    rw [houtput]
    exact hdata.2.1
  have hnormError : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(profileFourierOutput c k).eval z - R.eval z‖ ≤ 2 * (n + 1 : ℕ) * τ := by
    intro z hz
    rw [houtput]
    have hv := hdata.2.2 z hz
    exact hv.trans_eq (by ring)
  refine ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hcoeff, hdegreeOut, ?_⟩
  intro z hz
  refine ⟨hnormError z hz, ?_⟩
  have hδ : 0 ≤ 2 * (n + 1 : ℕ) * τ := by positivity
  have hnormReverse : ‖R.eval z - (profileFourierOutput c k).eval z‖ ≤
      2 * (n + 1 : ℕ) * τ := by
    rw [norm_sub_rev]
    exact hnormError z hz
  have hsq := squared_norm_error_of_norm_error (R.eval z)
    ((profileFourierOutput c k).eval z) 1 (2 * (n + 1 : ℕ) * τ)
    hδ (hRnorm z hz) hnormReverse
  have hre : (laurentEval c z).re = ‖R.eval z‖ ^ 2 := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
  calc
    |‖(profileFourierOutput c k).eval z‖ ^ 2 - (laurentEval c z).re| =
        |‖(profileFourierOutput c k).eval z‖ ^ 2 - ‖R.eval z‖ ^ 2| := by rw [hre]
    _ ≤ 2 * 1 * (2 * (n + 1 : ℕ) * τ) + (2 * (n + 1 : ℕ) * τ) ^ 2 := hsq
    _ = (2 * (n + 1 : ℕ) * τ) * (2 + 2 * (n + 1 : ℕ) * τ) := by ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

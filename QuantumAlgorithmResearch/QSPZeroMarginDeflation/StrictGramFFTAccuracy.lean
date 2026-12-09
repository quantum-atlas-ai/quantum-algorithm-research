module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTOuter
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem fft_exp_error (x y : ℂ) (τ : ℝ)
    (_hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hx : ‖Complex.exp x‖ ≤ 1) (he : ‖y - x‖ ≤ τ) :
    ‖Complex.exp y - Complex.exp x‖ ≤ 2 * τ := by
  have he1 : ‖y - x‖ ≤ 1 := he.trans (by linarith)
  have hid : Complex.exp y - Complex.exp x = Complex.exp x * (Complex.exp (y - x) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    rw [show x + (y - x) = y by ring]
  rw [hid, norm_mul]
  calc
    _ ≤ 1 * (2 * ‖y - x‖) := mul_le_mul hx
      (Complex.norm_exp_sub_one_le he1) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * τ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left he (by norm_num)

/-- R82/G478: the actual zero-floor half-log, exponential and final FFT. -/
theorem strict_gram_fft_accuracy_certificate :
    ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictGramFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z) ∧
    (∀ l : Fin (d + 1),
      ‖hermitianProfileFFT (generalFloorProfile p 0) k (Fin.ofNat (2 ^ k) l.val) - R.coeff l.val‖ ≤ 2 * τ) ∧
    (hermitianProfileFFTOutput (generalFloorProfile p 0) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(hermitianProfileFFTOutput (generalFloorProfile p 0) k).eval z - R.eval z‖ ≤ 2 * (d + 1 : ℕ) * τ ∧
      |‖(hermitianProfileFFTOutput (generalFloorProfile p 0) k).eval z‖ ^ 2 -
        (gramCauchyAnnulusProfile p 0 z).re| ≤
        (2 * (d + 1 : ℕ) * τ) * (2 + 2 * (d + 1 : ℕ) * τ)) := by
  intro n k p δ τ hn hδ hδ1 hP hk hfit hτ hτhalf hthreshold
  let c := generalFloorProfile p 0
  let α := δ / generalFloorScale p
  let r := gramCauchyAnnulusRadius n δ
  have hb := strict_gram_circle_bounds n p δ hδ hδ1 hP
  have hα : 0 < α := hb.1
  have hαone : α ≤ 1 := hb.2.1
  have hmass : hermitianProfileMass c ≤ 1 := general_floor_profile_mass p 0 (by norm_num) (by norm_num)
  have hrad := gram_cauchy_annulus_radius_certificate n δ hn hδ hδ1
  have hr : 1 < r := hrad.1
  have hr2 : r ≤ 2 := hrad.2.1
  obtain ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hRexp, _⟩ :=
    strict_gram_outer_certificate n p δ hn hδ hδ1 hP
  let ω : ℂ := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let f : ℂ → ℂ := fun z => Complex.log (complexLaurentEval c z)
  let B : ℝ := Real.log (2 / α) + Real.pi / 2
  let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
  let logSamples : Fin (2 ^ k) → ℂ :=
    fun j => ((Real.log (complexLaurentEval c (ω ^ j.val)).re : ℝ) : ℂ)
  let half : Fin (2 ^ k) → ℂ := (sampleHalfProjectionRun k logSamples).1
  let expSamples : Fin (2 ^ k) → ℂ := fun j => Complex.exp (half j)
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hgridNorm (j : Fin (2 ^ k)) : ‖ω ^ j.val‖ = 1 := by
    rw [norm_pow, hωnorm, one_pow]
  have hRnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ≤ 1 := by
    intro z hz
    have hFnorm : ‖complexLaurentEval c z‖ ≤ 1 := by
      exact (hermitian_profile_circle_norm c z hz).trans hmass
    have hre : (complexLaurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [gramCauchyAnnulusProfile, Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
    have hsq : ‖R.eval z‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact (Complex.re_le_norm _).trans hFnorm
    nlinarith [norm_nonneg (R.eval z)]
  have hlogCircle : ∀ z : ℂ, ‖z‖ = 1 →
      ((Real.log (complexLaurentEval c z).re : ℝ) : ℂ) = f z := by
    intro z hz
    have hre : (complexLaurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [gramCauchyAnnulusProfile, Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
    calc
      ((Real.log (complexLaurentEval c z).re : ℝ) : ℂ) =
          ((Real.log (‖R.eval z‖ ^ 2) : ℝ) : ℂ) := by rw [hre]
      _ = Complex.log ((‖R.eval z‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofReal_log (sq_nonneg ‖R.eval z‖)
      _ = f z := congrArg Complex.log (hRcircle z hz).symm
  have hlogSamples : logSamples = fun j => f (ω ^ j.val) := by
    funext j
    change ((Real.log (complexLaurentEval c (ω ^ j.val)).re : ℝ) : ℂ) = f (ω ^ j.val)
    exact hlogCircle _ (hgridNorm j)
  have ha (l : ℕ) : a (l : ℤ) = hermitianLogCoefficient c l :=
    (hermitianLogCoefficient_eq_fourierCoeff c l).symm
  have ha0 : a 0 = hermitianLogCoefficient c 0 := ha 0
  have houter (z : ℂ) : outerHalfSeries a z = hermitianLogSeries c z := by
    unfold outerHalfSeries hermitianLogSeries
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
  have hlog := strict_gram_log_fourier_certificate n p δ hn hδ hδ1 hP
  have hprojection := annulus_half_projection_error f r B k (2 ^ k / 2)
    hr hr2 hB hK hNK hlog.1 hlog.2.1
  have hhalfError : ∀ j : Fin (2 ^ k),
      ‖half j - hermitianLogSeries c (ω ^ j.val)‖ ≤ τ := by
    intro j
    have hj := hprojection j
    change ‖(sampleHalfProjectionRun k (fun l => f (ω ^ l.val))).1 j -
      outerHalfSeries a (ω ^ j.val)‖ ≤ 4 * B / ((r - 1) * r ^ (2 ^ k / 2)) at hj
    rw [← hlogSamples, houter] at hj
    exact hj.trans hthreshold
  have herror : ∀ j : Fin (2 ^ k),
      ‖expSamples j - R.eval (ω ^ j.val)‖ ≤ 2 * τ := by
    intro j
    have hExpNorm : ‖Complex.exp (hermitianLogSeries c (ω ^ j.val))‖ ≤ 1 := by
      rw [hRexp _ (hgridNorm j).le]
      exact hRnorm _ (hgridNorm j)
    have he := fft_exp_error (hermitianLogSeries c (ω ^ j.val)) (half j) τ
      hτ hτhalf hExpNorm (hhalfError j)
    rw [hRexp _ (hgridNorm j).le] at he
    exact he
  have hfitn : n + 1 ≤ 2 ^ k := by omega
  have htwoτ : 0 ≤ 2 * τ := mul_nonneg (by norm_num) hτ
  have hdata := actual_dft_polynomial_grid_error n k R expSamples (2 * τ)
    htwoτ hdegree hfitn herror
  have hcoeffRun : hermitianProfileFFT c k =
      (radixTwoNormalisedFourier k expSamples).1 :=
    rfl
  have hslot (l : Fin (n + 1)) : (Fin.ofNat (2 ^ k) l.val).val = l.val := by
    change l.val % (2 ^ k) = l.val
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le l.isLt hfitn)
  have hcoeff : ∀ l : Fin (n + 1),
      ‖hermitianProfileFFT c k (Fin.ofNat (2 ^ k) l.val) -
        R.coeff l.val‖ ≤ 2 * τ := by
    intro l
    rw [hcoeffRun]
    simpa only [hslot] using hdata.1 (Fin.ofNat (2 ^ k) l.val)
  have houtput : hermitianProfileFFTOutput c k =
      ∑ l : Fin (n + 1), C ((radixTwoNormalisedFourier k expSamples).1
        (Fin.ofNat (2 ^ k) l.val)) * X ^ l.val := by
    unfold hermitianProfileFFTOutput
    rw [hcoeffRun]
  have hdegreeOut : (hermitianProfileFFTOutput c k).natDegree ≤ n := by
    rw [houtput]
    exact hdata.2.1
  have hnormError : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(hermitianProfileFFTOutput c k).eval z - R.eval z‖ ≤ 2 * (n + 1 : ℕ) * τ := by
    intro z hz
    rw [houtput]
    have hv := hdata.2.2 z hz
    exact hv.trans_eq (by ring)
  refine ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hRexp, hcoeff, hdegreeOut, ?_⟩
  intro z hz
  refine ⟨hnormError z hz, ?_⟩
  have hδ : 0 ≤ 2 * (n + 1 : ℕ) * τ := by positivity
  have hnormReverse : ‖R.eval z - (hermitianProfileFFTOutput c k).eval z‖ ≤
      2 * (n + 1 : ℕ) * τ := by
    rw [norm_sub_rev]
    exact hnormError z hz
  have hsq := squared_norm_error_of_norm_error (R.eval z)
    ((hermitianProfileFFTOutput c k).eval z) 1 (2 * (n + 1 : ℕ) * τ)
    hδ (hRnorm z hz) hnormReverse
  have hre : (complexLaurentEval c z).re = ‖R.eval z‖ ^ 2 := by
    simpa only [gramCauchyAnnulusProfile, Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
  calc
    |‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 - (complexLaurentEval c z).re| =
        |‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 - ‖R.eval z‖ ^ 2| := by rw [hre]
    _ ≤ 2 * 1 * (2 * (n + 1 : ℕ) * τ) + (2 * (n + 1 : ℕ) * τ) ^ 2 := hsq
    _ = (2 * (n + 1 : ℕ) * τ) * (2 + 2 * (n + 1 : ℕ) * τ) := by ring


end QuantumAlgorithmResearch.QSPZeroMarginDeflation

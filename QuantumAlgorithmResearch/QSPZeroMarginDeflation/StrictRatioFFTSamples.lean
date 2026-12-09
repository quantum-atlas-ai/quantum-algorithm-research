module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTAnnulus
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTAccuracy
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorSemantics
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Actual u/profile/half data, including full Nyquist, feed the ratio point
values; no previous fourth transform is executed or supplies the new values. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem actual_input_values (d k : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (strictRatioFFTExecutionRun p k).inputValues j =
      (generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val) :=
  general_floor_input_samples d k p hfit j

private theorem actual_profile_values (d k : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (strictRatioFFTExecutionRun p k).profileValues j =
      gramCauchyAnnulusProfile p 0 (strictRatioFFTOmega k ^ j.val) := by
  simpa only [strictRatioFFTExecutionRun, generalFloorRun, add_zero, strictRatioFFTOmega,
    gramCauchyAnnulusProfile] using general_floor_profile_samples d k p 0 hfit j

private theorem reflected_circle (R : Polynomial ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (R.map (starRingEnd ℂ)).eval ζ⁻¹ = star (R.eval ζ) := by
  rw [gram_cauchy_conjugate_coeff_eval, Complex.inv_eq_conj hζ]
  change star (R.eval (star (star ζ))) = star (R.eval ζ)
  rw [star_star]

private theorem negative_exp_ratio_error (u S H : ℂ) (m C τ : ℝ)
    (hm : 0 < m) (_hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (he : ‖H - S‖ ≤ τ)
    (hu : ‖u / ((m : ℂ) * star (Complex.exp S))‖ ≤ C) :
    ‖u * Complex.exp (-star H) / (m : ℂ) -
      u / ((m : ℂ) * star (Complex.exp S))‖ ≤ 2 * C * τ := by
  let w := u / ((m : ℂ) * star (Complex.exp S))
  have hn : star (Complex.exp S) ≠ 0 := star_ne_zero.mpr (Complex.exp_ne_zero S)
  have heq : Complex.exp (star (S - H)) =
      star (Complex.exp S) * Complex.exp (-star H) := by
    rw [star_sub, sub_eq_add_neg, Complex.exp_add]
    rw [Complex.star_def, Complex.exp_conj]
  have hw : w * Complex.exp (star (S - H)) = u * Complex.exp (-star H) / (m : ℂ) := by
    rw [heq]
    dsimp only [w]
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', hn]
  have hid : u * Complex.exp (-star H) / (m : ℂ) - w =
      w * (Complex.exp (star (S - H)) - 1) := by rw [mul_sub, hw, mul_one]
  have hpert : ‖star (S - H)‖ ≤ τ := by simpa only [norm_star, norm_sub_rev] using he
  have hC : 0 ≤ C := (norm_nonneg _).trans hu
  rw [hid, norm_mul]
  calc
    _ ≤ C * (2 * ‖star (S - H)‖) := mul_le_mul hu
      (Complex.norm_exp_sub_one_le (hpert.trans (by linarith))) (norm_nonneg _) hC
    _ ≤ 2 * C * τ := by nlinarith [mul_le_mul_of_nonneg_left hpert hC]

private theorem actual_half_error (n k : ℕ) (p : Fin (n + 1) → ℂ) (δ τ : ℝ) (R : Polynomial ℂ)
    (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ)
    (hspec : strictRatioOuterSpec p R) (hk : 1 ≤ k) (hfit : 2 * n < 2 ^ k)
    (hthreshold : strictRatioFFTErrorBound n (generalFloorScale p) δ k ≤ τ) :
    ∀ j : Fin (2 ^ k), ‖(strictRatioFFTExecutionRun p k).halfValues j -
      hermitianLogSeries (generalFloorProfile p 0) (strictRatioFFTOmega k ^ j.val)‖ ≤ τ := by
  let c := generalFloorProfile p 0
  let α := δ / generalFloorScale p
  let r := gramCauchyAnnulusRadius n δ
  have hb := strict_gram_circle_bounds n p δ hδ hδ1 hP
  have hα : 0 < α := hb.1
  have hαone : α ≤ 1 := hb.2.1
  have hrad := gram_cauchy_annulus_radius_certificate n δ hn hδ hδ1
  have hr : 1 < r := hrad.1
  have hr2 : r ≤ 2 := hrad.2.1
  let ω : ℂ := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let f : ℂ → ℂ := fun z => Complex.log (complexLaurentEval c z)
  let B : ℝ := Real.log (2 / α) + Real.pi / 2
  let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
  let logSamples : Fin (2 ^ k) → ℂ :=
    fun j => ((Real.log (complexLaurentEval c (ω ^ j.val)).re : ℝ) : ℂ)
  let half : Fin (2 ^ k) → ℂ := (sampleHalfProjectionRun k logSamples).1
  have hωnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hgridNorm (j : Fin (2 ^ k)) : ‖ω ^ j.val‖ = 1 := by
    rw [norm_pow, hωnorm, one_pow]
  have hlogCircle : ∀ z : ℂ, ‖z‖ = 1 →
      ((Real.log (complexLaurentEval c z).re : ℝ) : ℂ) = f z := by
    intro z hz
    have hre : (complexLaurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [gramCauchyAnnulusProfile, Complex.ofReal_re] using
        congrArg Complex.re (hspec.2.2.2.2.1 z hz)
    calc
      ((Real.log (complexLaurentEval c z).re : ℝ) : ℂ) =
          ((Real.log (‖R.eval z‖ ^ 2) : ℝ) : ℂ) := by rw [hre]
      _ = Complex.log ((‖R.eval z‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofReal_log (sq_nonneg ‖R.eval z‖)
      _ = f z := congrArg Complex.log (hspec.2.2.2.2.1 z hz).symm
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

  have hlogs : (fun j : Fin (2 ^ k) =>
      ((Real.log ((strictRatioFFTExecutionRun p k).profileValues j).re : ℝ) : ℂ)) = logSamples := by
    funext j
    rw [actual_profile_values n k p (by omega) j]
    rfl
  intro j
  change ‖(sampleHalfProjectionRun k (fun l =>
    ((Real.log ((strictRatioFFTExecutionRun p k).profileValues l).re : ℝ) : ℂ))).1 j -
      hermitianLogSeries c (ω ^ j.val)‖ ≤ τ
  rw [hlogs]
  exact hhalfError j

/-- R85/G489: actual input, zero-floor profile and negative-half ratio values. -/
theorem strict_ratio_samples_certificate :
    ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R → 1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictRatioFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  let run := strictRatioFFTExecutionRun p k
  let ω := strictRatioFFTOmega k
  (∀ j : Fin (2 ^ k), run.inputValues j = (generalFloorInput p).eval (ω ^ j.val) ∧
    run.profileValues j = gramCauchyAnnulusProfile p 0 (ω ^ j.val) ∧
    ‖run.ratioValues j - strictRatioFFTFunction p R (ω ^ j.val)‖ ≤
      2 * strictRatioFFTNormBound p δ * τ) ∧
  run.coefficients = (Qatlib.Concepts.LaurentPolys.ProfileFftBound.radixTwoNormalisedFourier k run.ratioValues).1 := by
  intro d k p δ τ R hd hδ hδ1 hP hspec hk hfit hτ hτhalf hbudget
  dsimp only
  have hhalves := actual_half_error d k p δ τ R hd hδ hδ1 hP hspec hk hfit hbudget
  have hb := strict_ratio_annulus_certificate d p δ R hd hδ hδ1 hP hspec
  have hrad := gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hs : 0 < Real.sqrt (generalFloorScale p) := Real.sqrt_pos.mpr hM
  refine ⟨?_, rfl⟩
  intro j
  have hz : ‖strictRatioFFTOmega k ^ j.val‖ = 1 := by
    rw [norm_pow]
    have hw : ‖strictRatioFFTOmega k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hw, one_pow]
  have hzA : strictRatioFFTOmega k ^ j.val ∈ gramCauchyAnnulusDomain d δ := by
    change (gramCauchyAnnulusRadius d δ)⁻¹ ≤ ‖strictRatioFFTOmega k ^ j.val‖ ∧
      ‖strictRatioFFTOmega k ^ j.val‖ ≤ gramCauchyAnnulusRadius d δ
    rw [hz]
    exact ⟨inv_le_one_of_one_le₀ hrad.1.le, hrad.1.le⟩
  have hspecExp := hspec.2.2.2.2.2 _ hz.le
  have href := reflected_circle R _ hz
  have hbound : ‖(generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val) /
      (((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) *
        star (Complex.exp (hermitianLogSeries (generalFloorProfile p 0) (strictRatioFFTOmega k ^ j.val))))‖ ≤
      strictRatioFFTNormBound p δ := by
    rw [hspecExp, ← href]
    exact hb.2.1 _ hzA
  have he := negative_exp_ratio_error ((generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val))
    (hermitianLogSeries (generalFloorProfile p 0) (strictRatioFFTOmega k ^ j.val))
    ((strictRatioFFTExecutionRun p k).halfValues j) (Real.sqrt (generalFloorScale p))
    (strictRatioFFTNormBound p δ) τ hs hτ hτhalf (hhalves j) hbound
  refine ⟨actual_input_values d k p (by omega) j, actual_profile_values d k p (by omega) j, ?_⟩
  rw [hspecExp, ← href] at he
  change ‖(strictRatioFFTExecutionRun p k).inputValues j *
    Complex.exp (-star ((strictRatioFFTExecutionRun p k).halfValues j)) /
      (((Real.sqrt (generalFloorScale p) : ℝ) : ℂ)) - _‖ ≤ _
  rw [actual_input_values d k p (by omega) j]
  exact he

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

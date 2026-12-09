module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileAnnulus
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCayleyTransport
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Normalized outer factors of strictly positive finite Laurent profiles

The generator is the actual finite Hermitian coefficient vector.  A strictly
positive circle gap excludes boundary zeros of its spectral factor, permitting
root reflection to a closed-disk-zero-free factor and positive-real-at-zero
normalization.  This is an existence and representation bridge, not an FFT
output program or a finite-precision root-finding algorithm.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial Qatlib

/-- The Hermitian extension of the existing outer-factor bridge: arbitrary strictly positive finite complex
Laurent data admits a normalized outer polynomial in the same degree budget.
The entire complex circle identity and the zero-bandwidth case are retained. -/
theorem hermitian_profile_outer_factor_exists :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ) (κ : ℝ), (c 0).im = 0 → 0 < κ →
      (∀ z : ℂ, ‖z‖ = 1 → κ ≤ (complexLaurentEval c z).re) →
      ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
        0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) := by
  intro m c κ hzero hκ hc
  have hnonnegative : complexLaurentNonnegative c := by
    constructor
    · simpa only [complexLaurentCoefficient, Int.natAbs_zero, dif_pos (by omega : 0 < m + 1),
        if_neg (by omega : ¬(0 : ℤ) < 0), Fin.zero_eta] using hzero
    · intro z hz
      exact hκ.le.trans (hc z hz)
  obtain ⟨A, hAd, hAc, _⟩ :=
    complex_laurent_circle_factor_polynomial c hnonnegative
  have hcircleA : ∀ z : ℂ, ‖z‖ = 1 →
      complexLaurentEval c z = ((‖A.eval z‖ ^ 2 : ℝ) : ℂ) := by
    intro z hz
    exact hAc z hz
  have hAn : ∀ z : ℂ, ‖z‖ = 1 → A.eval z ≠ 0 := by
    intro z hz hzero
    have hzeroProfile : (complexLaurentEval c z).re = 0 := by
      simpa [hzero] using congrArg Complex.re (hcircleA z hz)
    have hbound := hc z hz
    linarith
  obtain ⟨B, hBd, hBn, hBc⟩ := polynomial_outer_circle_factor A hAn
  have hB0 : B.eval 0 ≠ 0 := hBn 0 (by simp)
  let q : ℂ := (‖B.eval 0‖ : ℂ) / B.eval 0
  have hqnorm : ‖q‖ = 1 := by
    simp only [q, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hB0)
  have hqne : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hqnorm]; norm_num)
  have hq0 : q * B.eval 0 = (‖B.eval 0‖ : ℂ) := div_mul_cancel₀ _ hB0
  refine ⟨C q * B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul hqne]
    exact hBd.trans (by simpa using hAd)
  · simp only [eval_mul, eval_C, hq0, Complex.ofReal_re]
    exact norm_pos_iff.mpr hB0
  · simp only [eval_mul, eval_C, hq0, Complex.ofReal_im]
  · intro z hz
    rw [eval_mul, eval_C]
    exact mul_ne_zero hqne (hBn z hz)
  · intro z hz
    simp only [eval_mul, eval_C, norm_mul, hqnorm, one_mul, hBc z hz]
    exact hcircleA z hz

/-- The actual Hermitian profile determines the true normalized outer factor
and its Schwarz formula; no principal logarithm of the factor is assumed. -/
theorem hermitian_profile_schwarz
    (m : ℕ) (c : Fin (m + 1) → ℂ) (κ : ℝ)
    (hzero : (c 0).im = 0) (hκ : 0 < κ)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → κ ≤ (complexLaurentEval c z).re) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ m ∧
      0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → R.eval z = Complex.exp
        ((1 / (4 * Real.pi) : ℝ) •
          (∫ θ : ℝ in 0..2 * Real.pi,
            (Complex.exp (θ * Complex.I) + z) / (Complex.exp (θ * Complex.I) - z) *
              ((Real.log (complexLaurentEval c (Complex.exp (θ * Complex.I))).re : ℝ) : ℂ)))) := by
  obtain ⟨R, hd, hr, hi, hn, he⟩ := hermitian_profile_outer_factor_exists m c κ hzero hκ hc
  refine ⟨R, hd, hr, hi, hn, he, ?_⟩
  have hprofile (θ : ℝ) : (complexLaurentEval c (Complex.exp (θ * Complex.I))).re =
      ‖R.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (he _ (Complex.norm_exp_ofReal_mul_I θ))
  intro z hz
  simpa only [← hprofile] using polynomial_normalized_disk_schwarz R hr hi hn z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

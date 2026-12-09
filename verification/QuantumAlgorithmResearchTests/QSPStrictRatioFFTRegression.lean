import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTLaurent
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Independent complete frozen types; actual original-input ratio dataflow,
closed delta/epsilon endpoints and a nonzero pure-imaginary symmetric Laurent
consumer matching the Weiss input class. No unknown factor is an input. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.StrictRatioFFTRegression
open Polynomial QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R →
  (∀ ζ : ℂ, ζ ≠ 0 → gramCauchyAnnulusProfile p 0 ζ =
    R.eval ζ * (R.map (starRingEnd ℂ)).eval ζ⁻¹) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    R.eval ζ ≠ 0 ∧ (R.map (starRingEnd ℂ)).eval ζ⁻¹ ≠ 0) := strict_ratio_factor_certificate
#print axioms strict_ratio_factor_certificate

example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R →
  AnalyticOnNhd ℂ (strictRatioFFTFunction p R) (gramCauchyAnnulusDomain d δ) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    ‖strictRatioFFTFunction p R ζ‖ ≤ strictRatioFFTNormBound p δ) ∧
  (∀ n : ℤ, ‖strictRatioFFTFourier p R n‖ ≤
    strictRatioFFTNormBound p δ / gramCauchyAnnulusRadius d δ ^ n.natAbs) ∧
  Summable (fun n : ℤ => ‖strictRatioFFTFourier p R n‖) ∧
  (∀ θ : AddCircle (2 * Real.pi),
    HasSum (fun n : ℤ => strictRatioFFTFourier p R n * fourier n θ)
      (strictRatioFFTFunction p R (θ.toCircle : ℂ))) := strict_ratio_annulus_certificate
#print axioms strict_ratio_annulus_certificate

example :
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
  run.coefficients = (Qatlib.Concepts.LaurentPolys.ProfileFftBound.radixTwoNormalisedFourier k run.ratioValues).1 := strict_ratio_samples_certificate
#print axioms strict_ratio_samples_certificate

example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R → 1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictRatioFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  ∀ l : Fin (d + 1),
    ‖(strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2 ^ k) l.val) -
      strictRatioFFTFourier p R (l.val : ℤ)‖ ≤ 3 * strictRatioFFTNormBound p δ * τ := strict_ratio_fft_accuracy_certificate
#print axioms strict_ratio_fft_accuracy_certificate

example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec p R ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound d (generalFloorScale p) δ ε ∧
      (∀ l : Fin (d + 1),
        ‖(strictRatioFFTExecutionRun p k).coefficients (Fin.ofNat (2 ^ k) l.val) -
          strictRatioFFTFourier p R (l.val : ℤ)‖ ≤ ε) := strict_ratio_fft_coefficient_endpoint
#print axioms strict_ratio_fft_coefficient_endpoint

example :
  ∀ (d : ℕ) (β : Fin (2 * d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖strictRatioLaurentInput d β z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 4 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound (2 * d) (generalFloorScale β) δ ε ∧
      (∀ l : Fin (d + 1),
        ‖strictRatioLaurentOutput d k β l - strictRatioLaurentFourier d β R (l.val : ℤ)‖ ≤ ε) := strict_ratio_laurent_coefficient_endpoint
#print axioms strict_ratio_laurent_coefficient_endpoint

-- The producer really uses the negative conjugate and no comparison factor.
example (d k : ℕ) (p : Fin (d + 1) → ℂ) (j : Fin (2 ^ k)) :
    (strictRatioFFTExecutionRun p k).ratioValues j =
      (strictRatioFFTExecutionRun p k).inputValues j *
        Complex.exp (-star ((strictRatioFFTExecutionRun p k).halfValues j)) /
          (((Real.sqrt (generalFloorScale p) : ℝ) : ℂ)) := rfl

private def zeroPair : Fin 2 → ℂ := fun _ => 0

private theorem zero_input (z : ℂ) : (generalFloorInput zeroPair).eval z = 0 := by
  simp [generalFloorInput, laurentCoefficientPolynomial, zeroPair]

-- A factor producer would not have these zero ratio point values.
example (k : ℕ) (j : Fin (2 ^ k)) : (strictRatioFFTExecutionRun zeroPair k).ratioValues j = 0 := by
  have hu : (strictRatioFFTExecutionRun zeroPair k).inputValues j = 0 := by
    change (radixTwoPositiveFourier k (generalFloorInputBins zeroPair k)).1 j = 0
    rw [radixTwoPositiveFourier_root_semantics]
    simp [generalFloorInputBins, zeroPair]
  change (strictRatioFFTExecutionRun zeroPair k).inputValues j *
    Complex.exp (-star ((strictRatioFFTExecutionRun zeroPair k).halfValues j)) /
      (((Real.sqrt (generalFloorScale zeroPair) : ℝ) : ℂ)) = 0
  rw [hu]
  simp

example (R : Polynomial ℂ) (hR : strictRatioOuterSpec zeroPair R) : R.eval 0 ≠ 0 :=
  hR.2.2.2.1 0 (by norm_num)

-- Closed delta=epsilon=1 with the real original zero-floor execution.
example : ∃ (R : Polynomial ℂ) (k : ℕ), strictRatioOuterSpec zeroPair R ∧
    1 ≤ k ∧ 2 < 2 ^ k ∧
    ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound 1 (generalFloorScale zeroPair) 1 1 ∧
    (∀ l : Fin 2, ‖(strictRatioFFTExecutionRun zeroPair k).coefficients
      (Fin.ofNat (2 ^ k) l.val) - strictRatioFFTFourier zeroPair R (l.val : ℤ)‖ ≤ 1) := by
  obtain ⟨R, hR, ht⟩ := strict_ratio_fft_coefficient_endpoint 1 zeroPair 1 (by norm_num)
    (by norm_num) (by norm_num) (by intro z _; rw [zero_input]; norm_num)
  obtain ⟨k, hk, hfit, hN, hc⟩ := ht 1 (by norm_num) (by norm_num)
  exact ⟨R, k, hR, hk, hfit, hN, hc⟩

/-- b(z)=I*(z^-1+z)/4, a nonzero symmetric Laurent input. -/
private def imaginaryBeta : Fin 3 → ℂ := fun i => if i.val = 1 then 0 else Complex.I / 4

private theorem imaginary_polynomial (z : ℂ) :
    (generalFloorInput imaginaryBeta).eval z = Complex.I / 4 + Complex.I / 4 * z ^ 2 := by
  simp [generalFloorInput, laurentCoefficientPolynomial, imaginaryBeta, Fin.sum_univ_succ]

private theorem imaginary_laurent (z : ℂ) (hz : z ≠ 0) :
    strictRatioLaurentInput 1 imaginaryBeta z = Complex.I / 4 * (z⁻¹ + z) := by
  unfold strictRatioLaurentInput
  rw [imaginary_polynomial]
  norm_num
  field_simp

example : strictRatioLaurentInput 1 imaginaryBeta 1 = Complex.I / 2 := by
  rw [imaginary_laurent 1 (by norm_num)]
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example (z : ℂ) (hz : z ≠ 0) :
    strictRatioLaurentInput 1 imaginaryBeta z⁻¹ = strictRatioLaurentInput 1 imaginaryBeta z := by
  rw [imaginary_laurent _ (inv_ne_zero hz), imaginary_laurent z hz, inv_inv]
  ring

example (z : ℂ) (hz : ‖z‖ = 1) : (strictRatioLaurentInput 1 imaginaryBeta z).re = 0 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [imaginary_laurent z hz0, Complex.inv_eq_conj hz]
  norm_num [Complex.mul_re, Complex.div_re]

private theorem imaginary_margin : ∀ z : ℂ, ‖z‖ = 1 →
    ‖strictRatioLaurentInput 1 imaginaryBeta z‖ ≤ 1 - (1 / 2 : ℝ) := by
  intro z hz
  simp only [strictRatioLaurentInput, norm_mul, norm_zpow, hz, one_zpow, one_mul]
  rw [imaginary_polynomial]
  have hi : ‖(Complex.I : ℂ) / 4‖ = (1 / 4 : ℝ) := by norm_num [norm_div]
  calc
    _ ≤ ‖(Complex.I : ℂ) / 4‖ + ‖Complex.I / 4 * z ^ 2‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one, hi]; norm_num

-- Fixed nonzero original Laurent input/margin, every independent target epsilon.
example : ∃ R : Polynomial ℂ, strictRatioOuterSpec imaginaryBeta R ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 4 < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ strictRatioFFTSampleBound 2 (generalFloorScale imaginaryBeta) (1 / 2) ε ∧
      (∀ l : Fin 2, ‖strictRatioLaurentOutput 1 k imaginaryBeta l -
        strictRatioLaurentFourier 1 imaginaryBeta R (l.val : ℤ)‖ ≤ ε) :=
  strict_ratio_laurent_coefficient_endpoint 1 imaginaryBeta (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) imaginary_margin

end Qatlib.Tests.StrictRatioFFTRegression

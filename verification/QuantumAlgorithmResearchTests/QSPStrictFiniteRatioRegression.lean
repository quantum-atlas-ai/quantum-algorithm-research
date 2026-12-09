import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioLaurent
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictFiniteRatioRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G511: independent complete literal consumer.
example : ∀ (d k u : ℕ) (p : Fin (d + 1) → ℂ), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  strictFiniteRatioReference p k = (strictRatioFFTExecutionRun p k).ratioValues :=
  strict_finite_ratio_reference_eq
#print axioms strict_finite_ratio_reference_eq

-- G512: independent complete literal consumer.
example : ∀ (d k u a b : ℕ) (p : Fin (d + 1) → ℂ),
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  ∀ (j : Fin (2 ^ k)) (x : GaussianDyadicScalar),
  ‖gaussianScalarDecode a x - (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j‖ ≤
    1 / (2 : ℝ) ^ (b + 2 * (u + 1) + 3) →
  ‖gaussianScalarDecode b (gaussianSplitExp a (strictFiniteRatioNegConj x) (u + 2) b) -
    Complex.exp (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j))‖ ≤ 3 / (2 : ℝ) ^ b :=
  strict_finite_ratio_exp_error
#print axioms strict_finite_ratio_exp_error

-- G513: independent complete literal consumer.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let r := strictFiniteRatioRun d k u v input
  ∀ j : Fin (2 ^ k),
    r.samples[j.val] = gaussianIntegerMul r.half.logRun.first.values[j.val] r.exponentials[j.val] ∧
    ‖gaussianScalarDecode r.samplePrecision r.samples[j.val] - strictFiniteRatioReference (gaussianDyadicDecode input) k j‖ ≤
      ((2 : ℝ) ^ (2 * (u + 1)) + 6) / (2 : ℝ) ^ r.expPrecision :=
  strict_finite_ratio_samples_error
#print axioms strict_finite_ratio_samples_error

-- G514: independent complete literal consumer.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let r := strictFiniteRatioRun d k u v input
  ∀ j : Fin (2 ^ k),
    ‖gaussianScalarDecode (r.samplePrecision + k) r.fourth.values[j.val] -
      (strictRatioFFTExecutionRun (gaussianDyadicDecode input) k).coefficients j‖ ≤ 1 / (2 : ℝ) ^ (v + k) :=
  strict_finite_ratio_fourier_error
#print axioms strict_finite_ratio_fourier_error

-- G515: independent complete literal consumer.
example : ∀ (d u : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode input) R ∧
    ∀ t : ℕ, let k := strictFiniteRatioGrid d u t
    let a := strictFiniteRatioOutput d u t input
    1 ≤ k ∧ 2 * d < 2 ^ k ∧
    2 ^ k ≤ 1048576 * (d + 1) * (3 * (d + 1).size + 2 * u + t + 15) * 2 ^ ((u + 2) / 2) ∧
    a.coefficients.toArray.size = d + 1 ∧
    (∀ j : Fin (d + 1), ‖gaussianScalarDecode a.precision a.coefficients[j.val] -
      strictRatioFFTFourier (gaussianDyadicDecode input) R (j.val : ℤ)‖ ≤ 1 / (2 : ℝ) ^ t) :=
  strict_finite_ratio_endpoint
#print axioms strict_finite_ratio_endpoint

-- G516: independent complete literal consumer.
example : ∀ (d u : ℕ) (input : GaussianDyadicInput (2 * d)), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode input) z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode input) R ∧
    ∀ t : ℕ, let k := strictFiniteRatioGrid (2 * d) u t
    let a := strictFiniteRatioLaurentOutput d u t input
    4 * d < 2 ^ k ∧
    2 ^ k ≤ 1048576 * (2 * d + 1) * (3 * (2 * d + 1).size + 2 * u + t + 15) * 2 ^ ((u + 2) / 2) ∧
    a.coefficients.toArray.size = d + 1 ∧
    (∀ j : Fin (d + 1), ‖gaussianScalarDecode a.precision a.coefficients[j.val] -
      strictRatioLaurentFourier d (gaussianDyadicDecode input) R (j.val : ℤ)‖ ≤ 1 / (2 : ℝ) ^ t) :=
  strict_finite_ratio_laurent_endpoint
#print axioms strict_finite_ratio_laurent_endpoint

example : strictFiniteRatioNegConj (3,-5) = (-3,-5) := by decide
example : gaussianIntegerMul (2,-3) (-4,5) = (7,22) := by decide
example : strictFiniteRatioGrid 17 3 10 = 31 := by decide
example (a b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarDecode (a+b) (gaussianIntegerMul x y) = gaussianScalarDecode a x * gaussianScalarDecode b y :=
  strict_finite_ratio_mul_decode a b x y

private def quarterInput : GaussianDyadicInput 1 := ⟨2,fun _ => 1,fun _ => 0⟩
private theorem quarter_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode quarterInput)).eval z = (1+z)/4 := by
  have hc (i : Fin 2) : gaussianDyadicDecode quarterInput i = (1/4:ℂ) := by
    apply Complex.ext <;> norm_num [gaussianDyadicDecode,quarterInput]
  rw [generalFloorInput,laurentCoefficientPolynomial_eval]
  simp [hc,Fin.sum_univ_succ]
  ring
private theorem quarter_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖(generalFloorInput (gaussianDyadicDecode quarterInput)).eval z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  rw [quarter_eval,norm_div]
  have h := norm_add_le (1:ℂ) z
  simp only [norm_one,hz] at h
  norm_num
  linarith
example : ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode quarterInput) R ∧
    ∀ t : ℕ, ∀ j : Fin 2,
      let a := strictFiniteRatioOutput 1 1 t quarterInput
      ‖gaussianScalarDecode a.precision a.coefficients[j.val]-
        strictRatioFFTFourier (gaussianDyadicDecode quarterInput) R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t := by
  obtain ⟨R,hr,ht⟩ := strict_finite_ratio_endpoint 1 1 quarterInput (by decide) quarter_promise
  exact ⟨R,hr,fun t => (ht t).2.2.2.2⟩

-- Actual first values, rather than a second input transform, supply the product.
example (d k u v : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    let r := strictFiniteRatioRun d k u v input
    r.samples[j.val] = gaussianIntegerMul r.half.logRun.first.values[j.val] r.exponentials[j.val] := by
  simp only [strictFiniteRatioRun,Vector.getElem_ofFn]

-- The Laurent decoder is only a finite slice of this same returned array.
example (d u t : ℕ) (input : GaussianDyadicInput (2*d)) (j : Fin (d+1)) :
    (strictFiniteRatioLaurentOutput d u t input).coefficients[j.val] =
      (strictFiniteRatioOutput (2*d) u t input).coefficients[j.val+d]'(by have := j.isLt; omega) := by
  simp only [strictFiniteRatioLaurentOutput,Vector.getElem_ofFn]
-- A nonzero pure-imaginary reciprocal Laurent input, not merely a zero fixture.
private def imaginaryInput : GaussianDyadicInput 2 := ⟨2,fun _ => 0,fun i => if i.val=1 then 0 else 1⟩
private theorem imaginary_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode imaginaryInput)).eval z = Complex.I*(1+z^2)/4 := by
  have hc : gaussianDyadicDecode imaginaryInput = fun i : Fin 3 => if i.val=1 then 0 else Complex.I/4 := by
    funext i
    fin_cases i <;> apply Complex.ext <;> norm_num [gaussianDyadicDecode,imaginaryInput]
  rw [hc,generalFloorInput,laurentCoefficientPolynomial_eval]
  simp [Fin.sum_univ_succ]
  ring
private theorem imaginary_promise : ∀ z : ℂ, ‖z‖=1 →
    ‖strictRatioLaurentInput 1 (gaussianDyadicDecode imaginaryInput) z‖ ≤ 1-1/(2:ℝ)^1 := by
  intro z hz
  simp only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul]
  rw [imaginary_eval,norm_div,norm_mul,Complex.norm_I,one_mul]
  have hh := norm_add_le (1:ℂ) (z^2)
  simp only [norm_one,norm_pow,hz,one_pow] at hh
  norm_num
  linarith
example : ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode imaginaryInput) R ∧
    ∀ t : ℕ, ∀ j : Fin 2,
      let a := strictFiniteRatioLaurentOutput 1 1 t imaginaryInput
      ‖gaussianScalarDecode a.precision a.coefficients[j.val] -
        strictRatioLaurentFourier 1 (gaussianDyadicDecode imaginaryInput) R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t := by
  obtain ⟨R,hr,ht⟩ := strict_finite_ratio_laurent_endpoint 1 1 imaginaryInput (by decide) imaginary_promise
  exact ⟨R,hr,fun t => (ht t).2.2.2⟩

end Qatlib.Tests.QSPStrictFiniteRatioRegression

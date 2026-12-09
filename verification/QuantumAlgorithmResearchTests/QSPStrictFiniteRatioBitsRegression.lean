import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioBits
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioLaurent
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictFiniteRatioBitsRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G517: independent complete literal consumer.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d),
  let r := strictFiniteRatioRun d k u v input
  r.output.precision ≤ 128 * (k + u + v + 16) ∧
  r.output.coefficients.toArray.size = d + 1 :=
  strict_finite_ratio_precision
#print axioms strict_finite_ratio_precision

-- G518: independent complete literal consumer.
example : ∀ (d k u v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let a := (strictFiniteRatioRun d k u v input).output
  ∀ j : Fin (d + 1),
    a.coefficients[j.val].1.natAbs.size ≤ a.precision + 2 * u + 4 ∧
    a.coefficients[j.val].2.natAbs.size ≤ a.precision + 2 * u + 4 :=
  strict_finite_ratio_output_bits
#print axioms strict_finite_ratio_output_bits

-- G519: independent complete literal consumer.
example : ∀ (d u t : ℕ) (input : GaussianDyadicInput d),
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  let k := strictFiniteRatioGrid d u t
  let a := strictFiniteRatioOutput d u t input
  a.precision ≤ 128 * (k + u + t + 18) ∧
  a.coefficients.toArray.size = d + 1 ∧
  gaussianArrayPayload a ≤ 512 * (d + 1) * (k + u + t + 18) :=
  strict_finite_ratio_payload
#print axioms strict_finite_ratio_payload

-- Total header/length facts do not silently require a nonzero degree.
example (u v : ℕ) (input : GaussianDyadicInput 0) :
    (strictFiniteRatioRun 0 0 u v input).output.coefficients.toArray.size=1 :=
  (strict_finite_ratio_precision 0 0 u v input).2
-- Unrelated input encoding precision does not enter the output header.
example (d k u v : ℕ) (x y : GaussianDyadicInput d) :
    (strictFiniteRatioRun d k u v x).output.precision =
      (strictFiniteRatioRun d k u v y).output.precision := by
  simp only [strictFiniteRatioRun,strictFiniteHalfRun,strictFiniteLogRun]
private def zeroInput : GaussianDyadicInput 0 := ⟨0,fun _ => 0,fun _ => 0⟩
example (t : ℕ) :
    gaussianArrayPayload (strictFiniteRatioOutput 0 0 t zeroInput) ≤
      512*(strictFiniteRatioGrid 0 0 t+t+18) := by
  have hp : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode zeroInput)).eval z‖ ≤ 1-1/(2:ℝ)^0 := by
    intro z _
    have hz : gaussianDyadicDecode zeroInput = fun _ => (0:ℂ) := by
      funext i
      apply Complex.ext <;> norm_num [gaussianDyadicDecode,zeroInput]
    rw [hz]
    simp [generalFloorInput,Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_one] using
    (strict_finite_ratio_payload 0 0 t zeroInput hp).2.2
-- Accuracy and actual encoding are simultaneous on one finite Laurent array.
example (d u : ℕ) (input : GaussianDyadicInput (2*d)) (hd : 0<d)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode input) z‖ ≤ 1-1/(2:ℝ)^u) :
    ∃ R : Polynomial ℂ, strictRatioOuterSpec (gaussianDyadicDecode input) R ∧
      ∀ t : ℕ, let a := strictFiniteRatioLaurentOutput d u t input
      (∀ j : Fin (d+1), ‖gaussianScalarDecode a.precision a.coefficients[j.val]-
        strictRatioLaurentFourier d (gaussianDyadicDecode input) R (j.val:ℤ)‖ ≤ 1/(2:ℝ)^t) ∧
      gaussianArrayPayload a ≤ 512*(d+1)*(strictFiniteRatioGrid (2*d) u t+u+t+18) := by
  obtain ⟨R,hr,ht⟩ := strict_finite_ratio_laurent_endpoint d u input hd hp
  exact ⟨R,hr,fun t => ⟨(ht t).2.2.2,(strict_finite_ratio_laurent_encoding d u t input hp).2.2⟩⟩
#print axioms strict_finite_ratio_laurent_encoding
end Qatlib.Tests.QSPStrictFiniteRatioBitsRegression

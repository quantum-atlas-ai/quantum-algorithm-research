import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryOutput
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPBinaryOutputRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G231: complete literal contract.
example : ∀ (d k E : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  d + 1 ≤ 2 ^ k →
  let r := gaussianBinaryExtract d k E xs
  r.output = gaussianArrayMaterialize (⟨E,
    fun i => xs[(Fin.ofNat (2 ^ k) i.val).val].1,
    fun i => xs[(Fin.ofNat (2 ^ k) i.val).val].2⟩ : GaussianDyadicInput d) ∧
  (∀ W : ℕ, (∀ j : Fin (2 ^ k), GaussianScalarBits xs[j.val] W) →
    r.charge ≤ 64 * (d + 1) * (W + k + E.size + (d + 1).size + 4)) := gaussian_binary_extract_certificate
#print axioms gaussian_binary_extract_certificate

-- G232: complete literal contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryOutputFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
  r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.sourceCharge + r.fftCharge + r.pointCharge + r.outputCharge ≤ 137438953472 *
    ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := gaussian_binary_output_finite_certificate
#print axioms gaussian_binary_output_finite_certificate

-- Direct extraction preserves signed values without wrapping valid indices.
private def four : Vector GaussianDyadicScalar 4 := Vector.ofFn ![(-3, 1), (1, -1), (-1, 3), (7, 9)]
example : (gaussianBinaryOutputEntry 2 1 four).1 = (1, -1) := by decide
example : (gaussianBinaryOutputEntry 2 4 four).1 = (0, 0) := by decide
example : (gaussianBinaryExtract 1 2 8 four).output.coefficients = Vector.ofFn ![(-3, 1), (1, -1)] := by
  apply Vector.ext
  intro i hi
  simp only [gaussianBinaryExtract, Vector.getElem_map, Vector.getElem_ofFn]
  interval_cases i <;> rfl
example : (gaussianBinaryExtract 0 0 0 (Vector.ofFn (fun _ => (0, 0)))).charge > 0 := by decide
private def saturated : GaussianDyadicArray 1 := ⟨1, Vector.ofFn ![(1, 0), (0, 1)]⟩
private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, gaussianArrayInput, saturated, Complex.mul_re, Complex.mul_im] <;> ring
private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith


example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
        (generalFloorBinaryOutputFiniteRun 1 t saturated).output))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_binary_output_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.1 z hz).1

end Qatlib.Tests.QSPBinaryOutputRegression

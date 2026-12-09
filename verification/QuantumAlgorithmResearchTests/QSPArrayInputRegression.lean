import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArray
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPArrayInputRegression
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- G210: exact full frozen type.
example : ∀ (d : ℕ) (a : GaussianDyadicInput d) (x : GaussianDyadicArray d),
  gaussianArrayInput (gaussianArrayMaterialize a) = a ∧
  gaussianArrayMaterialize (gaussianArrayInput x) = x := gaussian_array_roundtrips

#print axioms gaussian_array_roundtrips

-- G211: exact full frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let out := gaussianArrayFiniteOutput d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
  gaussianArrayInput out = generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input) ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := gaussian_array_finite_residual

#print axioms gaussian_array_finite_residual

-- G212: exact full frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let out := gaussianArrayFiniteOutput d t input
  out.coefficients.toArray.size = d + 1 ∧
  gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) := gaussian_array_output_payload

#print axioms gaussian_array_output_payload

private def saturated : GaussianDyadicArray 1 :=
  ⟨1, Vector.ofFn ![(1, 0), (0, 1)]⟩
private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z =
      (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, gaussianArrayInput, saturated,
      Complex.mul_re, Complex.mul_im] <;> ring
private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]; norm_num
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (gaussianArrayFiniteOutput 1 t saturated)))) z ≤
        1 / (2 : ℝ) ^ t :=
  (((gaussian_array_finite_residual 1 t saturated (by decide) saturated_circle).2.2) z hz).1
example (t : ℕ) :
    let a := gaussianArrayFiniteOutput 1 t saturated
    a.coefficients.toArray.size = 2 ∧ gaussianArrayPayload a ≤ a.precision.size + 2*(2*a.precision+6) :=
  gaussian_array_output_payload 1 t saturated (by decide) saturated_circle

-- Literal index access, not an arbitrary supplied coefficient function.
example (d : ℕ) (a : GaussianDyadicArray d) (i : Fin (d + 1)) :
    ((gaussianArrayInput a).realNumerator i, (gaussianArrayInput a).imagNumerator i) =
      a.coefficients[i.val] := rfl
example : gaussianArrayPayload (⟨0, Vector.ofFn ![(0,0)]⟩ : GaussianDyadicArray 0) = 2 := by decide
example : gaussianArrayPayload (⟨1, Vector.ofFn ![(1,0),(0,1)]⟩ : GaussianDyadicArray 1) = 7 := by decide
example (x : GaussianDyadicArray 0) : gaussianArrayMaterialize (gaussianArrayInput x) = x :=
  gaussian_array_materialize_input 0 x

end Qatlib.Tests.QSPArrayInputRegression

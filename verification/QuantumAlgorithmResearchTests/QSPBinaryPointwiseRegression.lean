import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwise
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPBinaryPointwiseRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G228: full literal contract.
example : ∀ (b s : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianBinaryDefectCore ((2 : ℤ) ^ s)
    ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x
  r.value = gaussianIntegerDefect b s x ∧
  (∀ W : ℕ, (∀ z ∈ gaussianDefectWork b s x, z.natAbs.size ≤ W) →
    r.charge ≤ 1024 * (W + 1) ^ 2) := gaussian_binary_defect_certificate
#print axioms gaussian_binary_defect_certificate

-- G229: full literal contract.
example : ∀ (k : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  let r := gaussianBinaryHalfBins k xs
  r.values = gaussianHalfBins k xs ∧
  (∀ W : ℕ, (∀ j : Fin (2 ^ k), GaussianScalarBits xs[j.val] W) →
    r.charge ≤ 32 * 2 ^ k * (W + k + 2)) := gaussian_binary_half_certificate
#print axioms gaussian_binary_half_certificate

-- G230: full literal contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryPointwiseFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
  r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.sourceCharge + r.fftCharge + r.pointCharge ≤ 68719476736 *
    ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := gaussian_binary_pointwise_finite_certificate
#print axioms gaussian_binary_pointwise_finite_certificate

-- Negative defect values and their toNat zero are intentional total semantics.
example : (gaussianBinaryDefectCore 1 2 (2, 0)).value = -2 := by decide
example : (gaussianBinaryDefectCore 1 2 (2, 0)).value.toNat = 0 := by decide
example : (gaussianBinaryDefectSetup 0 0).dc = 2 := by decide
private def four : Vector GaussianDyadicScalar 4 := Vector.ofFn ![(-3, 1), (1, -1), (-1, 3), (7, 9)]
example : (gaussianBinaryHalfBins 2 four).values =
    Vector.ofFn ![(-3, 1), (2, -2), (-2, 6), (0, 0)] := by
  rw [gaussian_binary_half_value]
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl
example : (gaussianBinaryHalfBins 0 (Vector.ofFn (fun _ => (-3, 1)))).values =
    Vector.ofFn (fun _ => (-3, 1)) := by
  rw [gaussian_binary_half_value]
  apply Vector.ext
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl
-- Even zero data pay read/branch/write fees at every index.
example : 0 < (gaussianBinaryHalfBins 2 (Vector.ofFn (fun _ => (0, 0)))).charge := by decide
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
        (generalFloorBinaryPointwiseFiniteRun 1 t saturated).output))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_binary_pointwise_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.1 z hz).1

end Qatlib.Tests.QSPBinaryPointwiseRegression

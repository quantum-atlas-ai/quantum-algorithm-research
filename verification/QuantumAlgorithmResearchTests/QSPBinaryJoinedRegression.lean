import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryJoined
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPBinaryJoinedRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G224: complete literal frozen type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  generalFloorPreparedBinaryRun d k s v
    (Vector.ofFn (gaussianShortShiftReencode input (gaussianOptimizedPrecisions k s v).first)) =
      generalFloorBinaryKernelRun d k s v input := gaussian_prepared_binary_run_eq
#print axioms gaussian_prepared_binary_run_eq

-- G225: complete literal frozen type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let r := generalFloorBinaryJoinedRun d k s v input
  r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) ∧
  r.charge = r.source.charge + r.kernel.fftCharge ∧
  r.charge ≤ 17179869184 *
    ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := gaussian_binary_joined_certificate
#print axioms gaussian_binary_joined_certificate

-- G226: complete literal frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryJoinedFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
  r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  gaussianArrayPayload r.output ≤ r.output.precision.size + (d + 1) * (2 * r.output.precision + 6) ∧
  r.sourceCharge + r.fftCharge ≤ 17179869184 *
    ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := gaussian_binary_joined_finite_certificate
#print axioms gaussian_binary_joined_finite_certificate

-- G227: complete literal frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let r := generalFloorBinaryJoinedFiniteRun d t input
  r.sourceCharge + r.fftCharge ≤ 18446744073709551616 *
    ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
      2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 3) := gaussian_binary_joined_public_bound
#print axioms gaussian_binary_joined_public_bound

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

-- One actual source conversion feeds the whole internally selected grid.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
        (generalFloorBinaryJoinedFiniteRun 1 t saturated).output))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_binary_joined_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.1 z hz).1

example (t : ℕ) :
    let r := generalFloorBinaryJoinedFiniteRun 1 t saturated
    r.sourceCharge + r.fftCharge ≤ 18446744073709551616 *
      ((gaussianArrayPayload saturated) ^ 2 + 2 ^ 2 * (3 * (1 + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (1 + 1).size + 16) ^ 3) :=
  gaussian_binary_joined_public_bound 1 t saturated (by decide) saturated_circle

-- Source equality is unconditional; even a giant encoded exponent is permitted.
example (e : ℕ) (xs : Vector GaussianDyadicScalar 2) (k s v : ℕ) :
    (generalFloorBinaryJoinedRun 1 k s v ⟨e, xs⟩).kernel =
      generalFloorBinaryKernelRun 1 k s v (gaussianArrayInput ⟨e, xs⟩) :=
  gaussian_binary_joined_kernel_eq 1 k s v ⟨e, xs⟩

example : gaussianArrayPayload saturated = 7 := by decide
example : gaussianSqrtGrid 1 5 = 29 := by decide

end Qatlib.Tests.QSPBinaryJoinedRegression

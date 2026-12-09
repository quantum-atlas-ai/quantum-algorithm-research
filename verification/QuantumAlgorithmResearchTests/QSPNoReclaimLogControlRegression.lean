import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicLogControl
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimLogControlRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G240: literal full frozen type, including all old control and fee fields.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedLogControlRun d k s v source).previous =
      generalFloorPreparedControlRun d k s v source := gaussian_prepared_log_control_value
#print axioms gaussian_prepared_log_control_value

-- G241: no external log positivity, accuracy, cutoff or word-bound premise.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    let r := generalFloorPreparedLogControlRun d k s v source.values
    r.logCharge ≤ 9903520314283042199192993792 * 2 ^ k * (k + s + v + 16) ^ 5 :=
  gaussian_log_control_stage_bound
#print axioms gaussian_log_control_stage_bound

-- G242: same original output, payload and all selected scopes, not total QSP time.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorLogControlFiniteRun d t input
    let out := r.previous.previous.output
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorFFTControlFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianLogControlSelectedCharge r ≤ 19807040628566084398385987584 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) :=
  gaussian_log_control_finite_certificate
#print axioms gaussian_log_control_finite_certificate

-- Exact public-record preservation does not require an input-validity promise.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorLogControlFiniteRun d t input).previous = generalFloorFFTControlFiniteRun d t input :=
  gaussian_log_control_finite_previous d t input
#print axioms gaussian_log_control_finite_previous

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
example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]; norm_num

-- All-circle accuracy, not just a checked FFT mesh, for the new execution.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
        (generalFloorLogControlFiniteRun 1 t saturated).previous.previous.output))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_log_control_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.1 z hz).1

-- The same saturated input pays the same-run selected budget.
example (t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (2 : ℕ).size + 2
    gaussianLogControlSelectedCharge (generalFloorLogControlFiniteRun 1 t saturated) ≤
      19807040628566084398385987584 * ((gaussianArrayPayload saturated) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) :=
  (gaussian_log_control_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.2.2

private def constantOne : GaussianDyadicArray 0 := ⟨0, #v[(1, 0)]⟩
private theorem constantOne_circle (z : ℂ) (_hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput constantOne))).eval z‖ ≤ 1 := by
  norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    Fin.sum_univ_succ, gaussianDyadicDecode, gaussianArrayInput, constantOne]
  change ‖(1 : ℂ)‖ ≤ 1
  norm_num

-- k=0: the local-stage fee still covers the one actual log at saturated P=1.
example :
    let source := gaussianBinarySourceArray 0 (gaussianOptimizedPrecisions 0 0 0).first constantOne
    (generalFloorPreparedLogControlRun 0 0 0 0 source.values).logCharge ≤
      9903520314283042199192993792 * 1 * 16 ^ 5 :=
  gaussian_log_control_stage_bound 0 0 0 0 constantOne (by decide) constantOne_circle

-- Zero input values do not make their materialization free: 8+16 scans.
example : gaussianLogInputCharge 0 (#v[0]) = 24 := by simp [gaussianLogInputCharge]

-- Total log-value erasure also retains zero and negative-log inputs.
example : (gaussianControlLogArray 0 0 0 1 (#v[0, 1])).values =
    (#v[0, 1]).map (fun u => (gaussianCountedIntegerLog 0 u 0).value) :=
  gaussian_control_log_array_value 0 0 0 1 (#v[0, 1])
example : (gaussianControlLogArray 0 1 0 0 (#v[1])).values =
    (#v[1]).map (fun u => (gaussianCountedIntegerLog 1 u 0).value) :=
  gaussian_control_log_array_value 0 1 0 0 (#v[1])

-- G243: literal public-parameter bound of the same selected fee.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    gaussianLogControlSelectedCharge (generalFloorLogControlFiniteRun d t input) ≤ 2 ^ 130 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 5) := gaussian_log_control_public_bound
#print axioms gaussian_log_control_public_bound

end Qatlib.Tests.QSPNoReclaimLogControlRegression

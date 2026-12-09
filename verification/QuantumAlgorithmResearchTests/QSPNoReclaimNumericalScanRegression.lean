import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicNumericalScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimNumericalScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G266: complete prior record, including all old selected fees.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedNumericalScanRun d k s v source).previous =
      generalFloorPreparedLogControlRun d k s v source := gaussian_prepared_numerical_scan_value
#print axioms gaussian_prepared_numerical_scan_value

-- G267: actual original input supplies every nonlinear/table work premise.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
    let r := generalFloorPreparedNumericalScanRun d k s v source.values
    r.splitCharge + r.tableCharge ≤ 2 ^ 140 * 2 ^ k * (k + s + v + 16) ^ 7 :=
  gaussian_numerical_scan_stage_bound
#print axioms gaussian_numerical_scan_stage_bound

-- G268: original all-circle contract and the same producer's selected scans.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorNumericalScanFiniteRun d t input
    let out := gaussianNumericalScanOutput r
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorLogControlFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianNumericalSelectedCharge r ≤ 2 ^ 142 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_numerical_scan_finite_certificate
#print axioms gaussian_numerical_scan_finite_certificate

-- G269: explicit public parameters of the same selected fee, not host timing.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    gaussianNumericalSelectedCharge (generalFloorNumericalScanFiniteRun d t input) ≤ 2 ^ 184 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 7) := gaussian_numerical_scan_public_bound
#print axioms gaussian_numerical_scan_public_bound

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

-- The actual new output has the original guarantee on EVERY unit-circle point.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
        (gaussianNumericalScanOutput (generalFloorNumericalScanFiniteRun 1 t saturated))))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_numerical_scan_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.1 z hz).1

-- The identical output also supplies the actual Bool filter's L2 Gram bound.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
      (gaussianNumericalScanOutput (generalFloorNumericalScanFiniteRun 1 t saturated))))
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_numerical_scan_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.1 z hz).2

-- This same non-real saturated input pays all the selected numerical scopes.
example (t : ℕ) :
    gaussianNumericalSelectedCharge (generalFloorNumericalScanFiniteRun 1 t saturated) ≤ 2 ^ 184 *
      ((gaussianArrayPayload saturated) ^ 2 + (1 + 1) ^ 2 * (3 * (1 + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (1 + 1).size + 16) ^ 7) :=
  gaussian_numerical_scan_public_bound 1 t saturated (by decide) saturated_circle

-- Record erasure needs no validity or strict-margin promise, including k=0.
example (source : Vector GaussianDyadicScalar 1) :
    (generalFloorPreparedNumericalScanRun 0 0 0 0 source).previous =
      generalFloorPreparedLogControlRun 0 0 0 0 source := gaussian_prepared_numerical_scan_value 0 0 0 0 source

private def constantOne : GaussianDyadicArray 0 := ⟨0, #v[(1, 0)]⟩
private theorem constantOne_circle (z : ℂ) (_hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput constantOne))).eval z‖ ≤ 1 := by
  norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    Fin.sum_univ_succ, gaussianDyadicDecode, gaussianArrayInput, constantOne]
  change ‖(1 : ℂ)‖ ≤ 1
  norm_num

-- A zero-level FFT is one real sample, not an empty numerical/table scope.
-- Fully saturated P=1 needs the actual positive floor, not a strict-margin input.
example :
    let source := gaussianBinarySourceArray 0 (gaussianOptimizedPrecisions 0 0 0).first constantOne
    let r := generalFloorPreparedNumericalScanRun 0 0 0 0 source.values
    r.splitCharge + r.tableCharge ≤ 2 ^ 140 * 1 * 16 ^ 7 :=
  gaussian_numerical_scan_stage_bound 0 0 0 0 constantOne (by decide) constantOne_circle

end Qatlib.Tests.QSPNoReclaimNumericalScanRegression

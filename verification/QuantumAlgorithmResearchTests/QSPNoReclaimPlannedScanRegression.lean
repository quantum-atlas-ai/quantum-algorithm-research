import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimPlannedScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G282: complete canonical type, preserving every preceding field.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorPlannedScanRun d k s P (P.last + k) source).previous =
      generalFloorPreparedNumericalScanRun d k s v source := gaussian_planned_scan_value
#print axioms gaussian_planned_scan_value

-- G283: structural scans require only array fit, not numerical validity.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
    d + 1 ≤ 2 ^ k →
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorPlannedScanRun d k s P (P.last + k) source).driverCharge ≤
      2 ^ 24 * 2 ^ k * (k + s + v + 16) := gaussian_planned_scan_stage_charge
#print axioms gaussian_planned_scan_stage_charge

-- G284: full same-output and same-execution resource contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorPlannedScanFiniteRun d t input
    let out := gaussianPlannedScanOutput r
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    r.previous = generalFloorNumericalScanFiniteRun d t input ∧
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    gaussianPlannedScanCharge r ≤ 2 ^ 144 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_planned_scan_finite_certificate
#print axioms gaussian_planned_scan_finite_certificate

-- G285: the same cost includes actual parameter selection, not a free oracle.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    gaussianPlannedScanCharge (generalFloorPlannedScanFiniteRun d t input) ≤ 2 ^ 186 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 7) := gaussian_planned_scan_public_bound
#print axioms gaussian_planned_scan_public_bound

-- Even invalid inputs retain complete total-value semantics.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorPlannedScanFiniteRun d t input).previous = generalFloorNumericalScanFiniteRun d t input :=
  gaussian_planned_scan_finite_previous d t input
#print axioms gaussian_planned_scan_finite_previous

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

-- Non-real zero-margin input, internally chosen plan, EVERY unit-circle point.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
      (gaussianPlannedScanOutput (generalFloorPlannedScanFiniteRun 1 t saturated))))
    circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t :=
  (gaussian_planned_scan_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.1 z hz

example (t : ℕ) :
    gaussianPlannedScanCharge (generalFloorPlannedScanFiniteRun 1 t saturated) ≤ 2 ^ 186 *
      ((gaussianArrayPayload saturated) ^ 2 + (1 + 1) ^ 2 * (3 * (1 + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (1 + 1).size + 16) ^ 7) :=
  gaussian_planned_scan_public_bound 1 t saturated (by decide) saturated_circle

-- k=0 is one sample, not an empty driver: no input-validity premise is added.
example (source : Vector GaussianDyadicScalar 1) :
    let P := gaussianOptimizedPrecisions 0 0 0
    (generalFloorPlannedScanRun 0 0 0 P (P.last + 0) source).driverCharge ≤ 2 ^ 24 * 1 * 16 :=
  gaussian_planned_scan_stage_charge 0 0 0 0 source (by decide)

-- The initial encoded exponent remains a bit-length cost in the public bound.
example (d t : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ (gaussianSqrtGrid d (t + 5))) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorPlannedScanFiniteRun d t input
    r.planCharge + r.driverCharge ≤ 2 ^ 28 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_planned_scan_extra_bound d t input hfit
#print axioms gaussian_planned_scan_extra_bound

end Qatlib.Tests.QSPNoReclaimPlannedScanRegression

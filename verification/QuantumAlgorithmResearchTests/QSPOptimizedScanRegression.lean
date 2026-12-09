import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPOptimizedScanRegression
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- G187: exact full frozen type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d),
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorOptimizedSourceKernelRun d k s v input
  r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) ∧
  r.source = gaussianBinarySourceArray d P.first input ∧
  r.charge = r.source.charge + r.kernel.fftCharge := gaussian_optimized_source_kernel_eq
#print axioms gaussian_optimized_source_kernel_eq

-- G188: exact full frozen type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := generalFloorOptimizedSourceKernelRun d k s v input
  r.kernel.output = (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).output ∧
  r.charge ≤ 8589934592 * (L ^ 2 + (2 ^ k) * A ^ 3) := gaussian_optimized_source_kernel_charge
#print axioms gaussian_optimized_source_kernel_charge

-- G189: exact full frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := generalFloorOptimizedSourceFiniteRun d t input
  let out := gaussianArrayMaterialize r.kernel.output
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
  out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
  r.charge ≤ 8589934592 * (L ^ 2 + (2 ^ k) * A ^ 3) := gaussian_optimized_source_finite_certificate
#print axioms gaussian_optimized_source_finite_certificate

private def saturated : GaussianDyadicArray 1 := ⟨1, Vector.ofFn ![(1, 0), (0, 1)]⟩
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

-- Use the internal sufficient grid, the original saturated non-real input,
-- the materialized output and this actual run's combined scan fee together.
example (t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (1 + 1 : ℕ).size + 2
    let A := k + s + v + 16
    let r := generalFloorOptimizedSourceFiniteRun 1 t saturated
    let out := gaussianArrayMaterialize r.kernel.output
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
        (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))) z ≤ 1 / (2 : ℝ) ^ t) ∧
    r.charge ≤ 8589934592 * ((gaussianArrayPayload saturated) ^ 2 + (2 ^ k) * A ^ 3) := by
  have h := gaussian_optimized_source_finite_certificate 1 t saturated (by decide) saturated_circle
  exact ⟨fun z hz => (h.2.2.1 z hz).1, h.2.2.2.2⟩

-- A huge source exponent is handled by the executed short branch; this
-- fixture reads only the materialized source and does not run a huge grid.
example : (generalFloorOptimizedSourceKernelRun 0 0 0 0
    ⟨2 ^ 128, Vector.ofFn ![(-19, 0)]⟩).source.values[0] = (-1, 0) := by
  let input : GaussianDyadicArray 0 := ⟨2 ^ 128, Vector.ofFn ![(-19, 0)]⟩
  change (generalFloorOptimizedSourceKernelRun 0 0 0 0 input).source.values[0] = _
  rw [(gaussian_optimized_source_kernel_eq 0 0 0 0 input).2.1,
    (gaussian_binary_source_array_certificate 0 (gaussianOptimizedPrecisions 0 0 0).first input).1]
  simp only [Vector.getElem_ofFn, gaussianShortShiftReencode, gaussianArrayInput, input]
  decide

end Qatlib.Tests.QSPOptimizedScanRegression

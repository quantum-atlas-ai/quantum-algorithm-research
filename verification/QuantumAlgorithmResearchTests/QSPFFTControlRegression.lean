import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPFFTControlRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G233: complete frozen literal type.
example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)),
  (gaussianFFTControl D k t xs).binary = gaussianBinaryFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) ∧
  (gaussianFFTControlPositive D k t xs).binary =
    gaussianBinaryPositiveFFT D k (gaussianFFTTableRead t) (fun j => xs[j.val]) := gaussian_fft_control_both_value
#print axioms gaussian_fft_control_both_value

-- G234: complete frozen literal type.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)), GaussianFFTTableShaped t →
  (GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val]) (2 ^ W - 1) →
    let r := gaussianFFTControl D k t xs
    r.binary.charge + r.controlCharge ≤ 16384 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2) ∧
  (GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1) →
    let r := gaussianFFTControlPositive D k t xs
    r.binary.charge + r.controlCharge ≤ 16384 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2) := gaussian_fft_control_certificate
#print axioms gaussian_fft_control_certificate

-- G235: complete frozen literal type.
example : ∀ (b k : ℕ),
  GaussianFFTTableShaped (gaussianFFTDirectStorage b k) ∧
  gaussianFFTTableRead (gaussianFFTDirectStorage b k) = gaussianDirectTwiddles b k := gaussian_fft_direct_storage_correct
#print axioms gaussian_fft_direct_storage_correct

-- G236: complete frozen literal type.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
  gaussianFFTControlErase (generalFloorPreparedControlRun d k s v source) =
    generalFloorPreparedPointwiseRun d k s v source := gaussian_prepared_control_value
#print axioms gaussian_prepared_control_value

-- G237: complete frozen literal type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
  let r := generalFloorPreparedControlRun d k s v source.values
  gaussianFFTControlStageCharge r ≤ 34359738368 * 2 ^ k * (k + s + v + 16) ^ 3 := gaussian_fft_control_stage_bound
#print axioms gaussian_fft_control_stage_bound

-- G238: complete frozen literal type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorFFTControlFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.output))
  r.previous = generalFloorBinaryOutputFiniteRun d t input ∧
  r.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.sourceCharge + r.previous.fftCharge + r.previous.pointCharge + r.previous.outputCharge + r.controlCharge ≤
    274877906944 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := gaussian_fft_control_finite_certificate
#print axioms gaussian_fft_control_finite_certificate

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


-- Original saturated complex input, internally selected sufficient grid.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
        (generalFloorFFTControlFiniteRun 1 t saturated).previous.output))) z ≤ 1 / (2 : ℝ) ^ t :=
  ((gaussian_fft_control_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.2.1 z hz).1

example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]; norm_num

-- Zero-level structure is not assigned zero cost simply because there is no butterfly.
example : (gaussianFFTControl 0 0 (Vector.ofFn Fin.elim0) (Vector.ofFn (fun _ => (0,0)))).controlCharge = 96 := by
  simp [gaussianFFTControl, gaussianFFTHeaderCharge, gaussianFFTMoveCharge ]

example : (gaussianFFTRoute 2 ⟨3, by decide⟩).val = 3 := by decide
example : (gaussianFFTRoute 2 ⟨4, by decide⟩).val = 0 := by decide
example : (gaussianFFTRoute 2 ⟨7, by decide⟩).val = 3 := by decide


-- G239: complete frozen literal type.
example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)), GaussianFFTTableShaped t →
  (gaussianFFTControl D k t xs).binary.run.products.size ≤ 2 * k + 1 ∧
  (gaussianFFTControl D k t xs).binary.run.additions.size ≤ 2 * k + 1 ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)), ∃ z : GaussianDyadicScalar,
    t[l.val][j.val]? = some z ∧ gaussianFFTTableRead t l j = z) := gaussian_fft_control_metadata
#print axioms gaussian_fft_control_metadata

end Qatlib.Tests.QSPFFTControlRegression

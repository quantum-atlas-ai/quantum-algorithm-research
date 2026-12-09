import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPBinaryFFTRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G218: complete literal frozen type.
example : ∀ (D k : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar),
  (gaussianBinaryFFT D k t f).run = gaussianSharedFFT (D : ℤ) k t f ∧
  (gaussianBinaryPositiveFFT D k t f).run = gaussianSharedPositiveFFT (D : ℤ) k t f := gaussian_binary_fft_both_value
#print axioms gaussian_binary_fft_both_value

-- G219: complete literal frozen type.
example : ∀ (D k W : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar),
  (GaussianFFTIntegerBounded (D : ℤ) k t f (2 ^ W - 1) →
    (gaussianBinaryFFT D k t f).charge ≤ 2048 * k * 2 ^ k * (W + 1) ^ 2) ∧
  (GaussianFFTIntegerBounded (D : ℤ) k t (fun j => gaussianScalarConj (f j)) (2 ^ W - 1) →
    (gaussianBinaryPositiveFFT D k t f).charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2) := gaussian_binary_fft_scan_certificate
#print axioms gaussian_binary_fft_scan_certificate

-- G220: complete literal frozen type.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let r := generalFloorBinaryKernelRun d k s v input
  r.output = (generalFloorOptimizedResourceRun d k s v input).output ∧
    r.fftCharge ≤ 4294967296 * (2 ^ k) * (k + s + v + 16) ^ 3 := gaussian_binary_kernel_certificate
#print axioms gaussian_binary_kernel_certificate

-- G221: complete literal frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let out := gaussianBinaryArrayOutput d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
  out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) := gaussian_binary_array_certificate
#print axioms gaussian_binary_array_certificate

-- Zero layer and sign-scan edge cases, including one scan unit per entry.
example (D : ℕ) (t : GaussianTwiddleTable 0) (f : Fin (2^0) → GaussianDyadicScalar) :
    (gaussianBinaryFFT D 0 t f).charge = 0 := rfl
example : (gaussianBinaryPositiveFFT 1 2 (fun _ _ => (1, 0)) (fun _ => (0, 0))).charge -
    (gaussianBinaryFFT 1 2 (fun _ _ => (1, 0)) (fun _ => (0, 0))).charge = 8 := by decide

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

-- The actual sufficient-grid array producer consumes validity of the original
-- saturated input, never an external FFT error or resource certificate.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated)))
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (gaussianBinaryArrayOutput 1 t saturated)))) z ≤
        1 / (2 : ℝ)^t :=
  ((gaussian_binary_array_certificate 1 t saturated (by decide) saturated_circle).2.2.1 z hz).1

example (t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (1 + 1).size + 2
    (generalFloorBinaryKernelRun 1 k s v (gaussianArrayInput saturated)).fftCharge ≤
      4294967296 * 2^k * (k+s+v+16)^3 := by
  dsimp only
  apply (gaussian_binary_kernel_certificate 1 _ _ _ (gaussianArrayInput saturated) ?_ saturated_circle).2
  have h := (gaussian_sqrt_grid_size 1 (t + 5)).2.1
  omega

example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]; norm_num

end Qatlib.Tests.QSPBinaryFFTRegression

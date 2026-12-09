import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryFFT
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArray
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! All four FFTs actually use binary numeric primitives. The unchanged
producer's validity discharges the local word premises; fftCharge excludes
the other stages and cannot be read as total program time or peak memory. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Intermediate FFTs and final output share the exact same finite values. -/
theorem gaussian_binary_kernel_stages (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let r := generalFloorBinaryKernelRun d k s v input
    let q := generalFloorOptimizedResourceRun d k s v input
    r.first.run = q.first ∧ r.second.run = q.second ∧ r.third.run = q.third ∧
      r.fourth.run = q.fourth ∧ r.output = q.output := by
  dsimp only [generalFloorBinaryKernelRun, generalFloorOptimizedResourceRun]
  simp only [gaussian_binary_fft_value, gaussian_binary_positive_value, Nat.cast_pow, Nat.cast_ofNat, true_and]

theorem gaussian_binary_kernel_value (d k s v : ℕ) (input : GaussianDyadicInput d) :
    (generalFloorBinaryKernelRun d k s v input).output =
      (generalFloorOptimizedResourceRun d k s v input).output :=
  (gaussian_binary_kernel_stages d k s v input).2.2.2.2

/-- G220: actual first/second/third/fourth fees use the new linear FFT words. -/
theorem gaussian_binary_kernel_certificate (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let r := generalFloorBinaryKernelRun d k s v input
    r.output = (generalFloorOptimizedResourceRun d k s v input).output ∧
      r.fftCharge ≤ 4294967296 * (2 ^ k) * (k + s + v + 16) ^ 3 := by
  refine ⟨gaussian_binary_kernel_value d k s v input, ?_⟩
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 256 * A
  let q := generalFloorOptimizedResourceRun d k s v input
  let r := generalFloorBinaryKernelRun d k s v input
  let padded : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0)
  have hdata := gaussian_optimized_four_fft_work d k s v input hfit hP
  change GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k q.firstTable.table
      (fun j => gaussianScalarConj (padded j)) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k q.halfTable.table (fun j => gaussianScalarConj q.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) (2 ^ W - 1) at hdata
  have he1 : r.first = gaussianBinaryPositiveFFT (2 ^ P.first) k q.firstTable.table padded := rfl
  have he2 : r.second = gaussianBinaryFFT (2 ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) := by
    dsimp only [r, q, P, generalFloorBinaryKernelRun, generalFloorOptimizedResourceRun]
    simp only [gaussian_binary_positive_value, Nat.cast_pow, Nat.cast_ofNat]
  have he3 : r.third = gaussianBinaryPositiveFFT (2 ^ P.half) k q.halfTable.table (fun j => q.bins[j.val]) := by
    dsimp only [r, q, P, generalFloorBinaryKernelRun, generalFloorOptimizedResourceRun]
    simp only [gaussian_binary_positive_value, gaussian_binary_fft_value, Nat.cast_pow, Nat.cast_ofNat]
  have he4 : r.fourth = gaussianBinaryFFT (2 ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) := by
    dsimp only [r, q, P, generalFloorBinaryKernelRun, generalFloorOptimizedResourceRun]
    simp only [gaussian_binary_positive_value, gaussian_binary_fft_value, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : r.first.charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 := by
    rw [he1]
    exact gaussian_binary_positive_charge (2 ^ P.first) k W _ _
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdata.1)
  have h2 : r.second.charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 := by
    rw [he2]
    apply (gaussian_binary_fft_charge (2 ^ P.log) k W _ _
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdata.2.1)).trans
    gcongr <;> omega
  have h3 : r.third.charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 := by
    rw [he3]
    exact gaussian_binary_positive_charge (2 ^ P.half) k W _ _
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdata.2.2.1)
  have h4 : r.fourth.charge ≤ 4096 * (k + 1) * 2 ^ k * (W + 1) ^ 2 := by
    rw [he4]
    apply (gaussian_binary_fft_charge (2 ^ P.last) k W _ _
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdata.2.2.2)).trans
    gcongr <;> omega
  have hk : k + 1 ≤ A := by dsimp only [A]; omega
  have hW : W + 1 ≤ 257 * A := by dsimp only [W, A]; omega
  change r.fftCharge ≤ 4294967296 * 2 ^ k * A ^ 3
  calc
    _ = r.first.charge + r.second.charge + r.third.charge + r.fourth.charge := rfl
    _ ≤ 16384 * (k + 1) * 2 ^ k * (W + 1) ^ 2 := by nlinarith only [h1, h2, h3, h4]
    _ ≤ 16384 * A * 2 ^ k * (257 * A) ^ 2 := by gcongr
    _ = 1082146816 * 2 ^ k * A ^ 3 := by ring
    _ ≤ 4294967296 * 2 ^ k * A ^ 3 := by gcongr; norm_num

/-- The materialized output is exactly the existing array producer, without
running that producer a second time during the new execution. -/
theorem gaussian_binary_array_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianBinaryArrayOutput d t input = gaussianArrayFiniteOutput d t input := by
  dsimp only [gaussianBinaryArrayOutput, gaussianArrayFiniteOutput]
  rw [gaussian_binary_kernel_value, gaussian_optimized_resource_output_eq]
  rfl

/-- G221: the unchanged circle/Gram/payload results now hold for the producer
which actually uses binary numerical primitives inside all four transforms. -/
theorem gaussian_binary_array_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let out := gaussianBinaryArrayOutput d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) := by
  dsimp only
  rw [gaussian_binary_array_eq]
  have h := gaussian_array_finite_residual d t input hd hP
  exact ⟨rfl, h.2.1, h.2.2, (gaussian_array_output_payload d t input hd hP).2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

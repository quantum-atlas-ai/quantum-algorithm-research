import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Source-array conversion and the binary FFT numerical scans are executed
and charged together. Remaining stages and storage are separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G187: the materialized charged source feeds exactly the same whole kernel,
including its actual stage values and FFT charges. -/
theorem gaussian_optimized_source_kernel_eq (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorOptimizedSourceKernelRun d k s v input
    r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) ∧
    r.source = gaussianBinarySourceArray d P.first input ∧
    r.charge = r.source.charge + r.kernel.fftCharge := by
  have heq (b : ℕ) := (gaussian_binary_source_array_certificate d b input).1
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  dsimp only [generalFloorOptimizedSourceKernelRun, generalFloorBinaryKernelRun]
  simp only [heq, Vector.getElem_ofFn]

/-- G188: one executed source+FFT scan fee has an explicit input-length bound.
No omitted table/log/split/control/storage fee is inferred from this result. -/
theorem gaussian_optimized_source_kernel_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let A := k + s + v + 16
    let L := gaussianArrayPayload input
    let r := generalFloorOptimizedSourceKernelRun d k s v input
    r.kernel.output = (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).output ∧
    r.charge ≤ 8589934592 * (L ^ 2 + (2 ^ k) * A ^ 3) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let N := 2 ^ k
  let r := generalFloorOptimizedSourceKernelRun d k s v input
  have heq := gaussian_optimized_source_kernel_eq d k s v input
  change r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) ∧
    r.source = gaussianBinarySourceArray d P.first input ∧
    r.charge = r.source.charge + r.kernel.fftCharge at heq
  have hk := gaussian_binary_kernel_certificate d k s v (gaussianArrayInput input) hfit hP
  have hout : r.kernel.output = (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).output := by
    rw [heq.1]
    exact hk.1
  have hfft : r.kernel.fftCharge ≤ 4294967296 * N * A ^ 3 := by
    rw [heq.1]
    exact hk.2
  have hsrc : r.source.charge ≤ 8192 * (L + P.first + 8) ^ 2 := by
    rw [heq.2.1]
    exact (gaussian_binary_source_array_certificate d P.first input).2
  have hA : 16 ≤ A := by dsimp [A]; omega
  have hN : 1 ≤ N := by dsimp [N]; exact Nat.one_le_two_pow
  have hb : P.first + 8 ≤ 33 * A := by
    have hp := (gaussian_optimized_precision_envelope k s v).1
    change P.first ≤ 32 * A at hp
    omega
  have hsq : (L + 33 * A) ^ 2 ≤ 2 * L ^ 2 + 2178 * A ^ 2 := by
    have h := two_mul_le_add_sq L (33 * A)
    nlinarith only [h]
  have hsource : r.source.charge ≤ 16384 * L ^ 2 + 17842176 * A ^ 2 := by
    have hsum : L + P.first + 8 ≤ L + 33 * A := by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left hb L
    have hp : (L + P.first + 8) ^ 2 ≤ (L + 33 * A) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hsum hsum
    calc
      _ ≤ 8192 * (L + 33 * A) ^ 2 := hsrc.trans (Nat.mul_le_mul_left 8192 hp)
      _ ≤ _ := by nlinarith only [hsq]
  have hA2 : A ^ 2 ≤ N * A ^ 3 := by
    have ha : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ (show 1 ≤ A by omega) (by decide : 2 ≤ 3)
    have hn := Nat.mul_le_mul_right (A ^ 3) hN
    nlinarith only [ha, hn]
  change r.kernel.output = _ ∧ r.charge ≤ 8589934592 * (L ^ 2 + N * A ^ 3)
  refine ⟨hout, ?_⟩
  rw [heq.2.2]
  nlinarith only [hsource, hfft, hA2, Nat.zero_le (L ^ 2), Nat.zero_le (N * A ^ 3)]

/-- G189: the same internally parameterized run supplies the original array
output, whole-circle/Gram certificate and restricted source+FFT fee. -/
theorem gaussian_optimized_source_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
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
    r.charge ≤ 8589934592 * (L ^ 2 + (2 ^ k) * A ^ 3) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorOptimizedSourceFiniteRun d t input
  let out := gaussianArrayMaterialize r.kernel.output
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hkernel : r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) :=
    (gaussian_optimized_source_kernel_eq d k s v input).1
  have hout : out = gaussianBinaryArrayOutput d t input := by
    dsimp only [out]
    rw [hkernel]
    rfl
  have hcorrect := gaussian_binary_array_certificate d t input hd hP
  rw [← hout] at hcorrect
  have hfee := (gaussian_optimized_source_kernel_charge d k s v input hfit hP).2
  exact ⟨hcorrect.1, hcorrect.2.1, hcorrect.2.2.1, hcorrect.2.2.2, hfee⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

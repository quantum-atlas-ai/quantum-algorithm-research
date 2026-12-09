import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPSplitScanPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G251: complete frozen record, including every old scan-fee field.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedSplitControlRun d k s v source).previous =
    generalFloorPreparedLogControlRun d k s v source :=
  gaussian_prepared_split_control_previous
#print axioms gaussian_prepared_split_control_previous

-- G252: no additional caller-side intermediate word/accuracy assumption.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedSplitControlRun d k s v source.values
  r.splitCharge ≤ (2 : ℕ) ^ 102 * 2 ^ k * (k + s + v + 16) ^ 7 :=
  gaussian_split_control_stage_charge
#print axioms gaussian_split_control_stage_charge

-- G253: complete literal original-input/all-circle/same-execution contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorSplitControlFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.output))
  r.previous = generalFloorLogControlFiniteRun d t input ∧
  r.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
    r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
    r.previous.previous.controlCharge + r.previous.logCharge + r.splitCharge ≤
      (2 : ℕ) ^ 103 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_split_control_finite_certificate
#print axioms gaussian_split_control_finite_certificate

-- The fourth FFT directly consumes the new split array from this third FFT.
example (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorPreparedSplitControlRun d k s v source
    r.previous.stages.fourth = gaussianFFTControl (2 ^ P.last) k (gaussianFFTDirectStorage P.last k)
      (gaussianLoopScanSplitArray P.half (s + 2) P.last r.previous.stages.third.binary.run.values).values ∧
    r.splitCharge =
      (gaussianLoopScanSplitArray P.half (s + 2) P.last r.previous.stages.third.binary.run.values).charge := by
  exact ⟨rfl, rfl⟩

-- Empty arrays still pay their header; they do not silently cost zero.
example (a B b : ℕ) (xs : Vector GaussianDyadicScalar 0) :
    (gaussianLoopScanSplitArray a B b xs).charge = a.size + B.size + b.size + 8 := by
  simp [gaussianLoopScanSplitArray]

-- Erasure is unconditional, so arbitrary signed/complex inputs are retained.
example (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    (gaussianLoopScanSplitArray a B b xs).values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) :=
  gaussian_loop_scan_split_array_values a B b xs
#print axioms gaussian_loop_scan_split_array_values

example (s v : ℕ) (source : Vector GaussianDyadicScalar 1) :
    (generalFloorPreparedSplitControlRun 0 0 s v source).previous =
      generalFloorPreparedLogControlRun 0 0 s v source :=
  gaussian_prepared_split_control_previous 0 0 s v source

example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorSplitControlFiniteRun d t input).previous =
      generalFloorLogControlFiniteRun d t input :=
  gaussian_split_control_finite_previous d t input
#print axioms gaussian_split_control_finite_previous

end Qatlib.Tests.QSPSplitScanPipelineRegression

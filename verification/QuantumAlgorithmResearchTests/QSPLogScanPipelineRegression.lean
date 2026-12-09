import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPLogScanPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- Literal complete G241, frozen before its proof. All stage fields are retained.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedLogControlRun d k s v source).stages =
    generalFloorPreparedControlRun d k s v source :=
  gaussian_prepared_log_control_stages
#print axioms gaussian_prepared_log_control_stages

-- Literal complete G240: original raw input, output, degree, full circle
-- residual/Gram bounds and the actual combined selected fee. No local word
-- premise or caller-supplied intermediate witness has been added.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorLogControlFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.output))
  r.previous = generalFloorFFTControlFiniteRun d t input ∧
  r.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.sourceCharge + r.previous.previous.fftCharge + r.previous.previous.pointCharge +
    r.previous.previous.outputCharge + r.previous.controlCharge + r.logCharge ≤
    19807040628566084398385987584 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) :=
  gaussian_log_control_finite_certificate
#print axioms gaussian_log_control_finite_certificate

-- All previous public fee fields are equal, not only the polynomial output.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorLogControlFiniteRun d t input).previous =
      generalFloorFFTControlFiniteRun d t input :=
  gaussian_log_control_finite_previous d t input
#print axioms gaussian_log_control_finite_previous
#print axioms gaussian_log_control_stage_charge

-- Definition-level consumer test: the second transform really uses the scan
-- log vector computed from this run's own first-FFT defects.
example (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorPreparedLogControlRun d k s v source
    let setup := gaussianBinaryDefectSetup P.first s
    let us := r.stages.first.binary.run.values.map
      (fun z => (gaussianBinaryDefectCore setup.scale setup.dc z).value.toNat)
    r.stages.second = gaussianFFTControl (2 ^ P.log) k (gaussianFFTDirectStorage P.log k)
      (gaussianScanLogArray (2 * P.first + s) P.log us).values := by
  dsimp only [generalFloorPreparedLogControlRun]
  simp only [gaussianScanIntToNat, Vector.map_map, Function.comp_def]

example (e b : ℕ) {m : ℕ} (us : Vector ℕ m) :
    (gaussianScanLogArray e b us).values =
      us.map (fun u => (gaussianCountedIntegerLog e u b).value) :=
  gaussian_scan_log_array_values e b us
#print axioms gaussian_scan_log_array_values

end Qatlib.Tests.QSPLogScanPipelineRegression

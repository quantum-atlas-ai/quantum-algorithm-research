import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitivePipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPFFTPrimitivePipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G341: complete frozen type.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedFFTPrimitiveRun d p source).previous = generalFloorPreparedFFTContextRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterFFTPrimitiveRun d t input).previous = generalFloorParameterFFTContextRun d t input) :=
  gaussian_fft_primitive_pipeline_records
#print axioms gaussian_fft_primitive_pipeline_records

-- G342: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterFFTPrimitiveRun d t input
  r.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  r.fftWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 :=
  gaussian_parameter_fft_primitive_bounds
#print axioms gaussian_parameter_fft_primitive_bounds

-- G343: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let prim := generalFloorParameterFFTPrimitiveRun d t input
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  prim.previous = generalFloorParameterFFTContextRun d t input ∧
  prim.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  prim.fftWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  prim.fftWordPeak = ctx.fftContextPeak + prim.primitivePeak ∧
  ctx.previous = generalFloorParameterFFTLifetimeRun d t input ∧
  ctx.fftContextPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) ∧
  live.previous = generalFloorParameterBoundaryRun d t input ∧
  live.fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) ∧
  r.previous = generalFloorParameterTableScanRun d t input ∧
  r.previous.previous = generalFloorParameterControlledSplitRun d t input ∧
  r.previous.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge ≤
      (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_fft_primitive_certificate
#print axioms gaussian_parameter_fft_primitive_certificate

-- First FFT: actual paid padding and actual paid table feed the new interpreter.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTPrimitiveRun d p source).previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = (gaussianFFTPrimitiveLivePositive (2 ^ p.first) p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous
      (gaussianBoundaryPad d (2 ^ p.k) source).values).previous.previous := rfl

-- The new third FFT consumes the actual second FFT's half-bin values.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTPrimitiveRun d p source).previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.third = (gaussianFFTPrimitiveLivePositive (2 ^ p.half) p.k
      (gaussianScanFFTStorage p.half p.k).previous.previous
      (gaussianBinaryHalfBins p.k stages.second.binary.run.values).values).previous.previous := rfl
-- The last FFT consumes the actual split array and its own paid table.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTPrimitiveRun d p source).previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = (gaussianFFTPrimitiveLive (2 ^ p.last) p.k
      (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianControlledSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.values).previous.previous := rfl
-- Second FFT: the new first result actually supplies defect conversion and log.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTPrimitiveRun d p source).previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    let setup := gaussianBinaryDefectSetup p.first p.s
    let defects := stages.first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
    let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
    let logs := gaussianScanLogArray (2 * p.first + p.s) p.log (inputs.map (fun z => z.value))
    stages.second = (gaussianFFTPrimitiveLive (2 ^ p.log) p.k
      (gaussianScanFFTStorage p.log p.k).previous.previous logs.values).previous.previous := rfl

example (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterFFTPrimitiveRun d t input
    r.fftWordPeak = r.previous.fftContextPeak + r.primitivePeak := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterFFTPrimitiveRun 0 t input).previous = generalFloorParameterFFTContextRun 0 t input :=
  gaussian_parameter_fft_primitive_previous 0 t input

end Qatlib.Tests.QSPFFTPrimitivePipelineRegression

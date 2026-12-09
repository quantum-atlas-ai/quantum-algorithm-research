import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupGenerationPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPSetupGenerationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G382: complete frozen literal.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedSetupGenerationRun d p source).previous = generalFloorPreparedLogStageRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterSetupGenerationRun d t input).previous = generalFloorParameterLogStageRun d t input) :=
  gaussian_setup_generation_records
#print axioms gaussian_setup_generation_records

-- G383: complete frozen literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let p := (gaussianParameterScan d t).value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorParameterSetupGenerationRun d t input
  r.setupGenerationPeak = (gaussianOuterSetupLifetime p).peak ∧
  r.setupWindowPeak = input.precision.size + gaussianVectorFootprint input.coefficients +
    (gaussianVectorFootprint source.values + r.setupGenerationPeak) ∧
  r.selectedWordPeak = max r.previous.selectedWordPeak r.setupWindowPeak :=
  gaussian_setup_generation_fields
#print axioms gaussian_setup_generation_fields

-- G384: complete frozen literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterSetupGenerationRun d t input
  r.setupGenerationPeak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
  r.setupWindowPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 17 * 2 ^ k * (k + s + v + 16) :=
  gaussian_setup_generation_window_bounds
#print axioms gaussian_setup_generation_window_bounds

-- G385: complete frozen literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let p := (gaussianParameterScan d t).value
  let source := gaussianBinarySourceArray d p.first input
  let raw := input.precision.size + gaussianVectorFootprint input.coefficients
  let r := generalFloorParameterSetupGenerationRun d t input
  max r.previous.selectedWordPeak r.setupGenerationPeak ≤ r.selectedWordPeak ∧
  (∀ phase ∈ (gaussianOuterSetupLifetime p).stages,
    raw + (gaussianVectorFootprint source.values + phase) ≤ r.selectedWordPeak) :=
  gaussian_setup_generation_coverage
#print axioms gaussian_setup_generation_coverage

-- G386: complete frozen literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let gen := generalFloorParameterSetupGenerationRun d t input
  let run := gen.previous
  let stage := run.previous
  let setup := stage.previous
  let prim := setup.previous
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  gen.previous = generalFloorParameterLogStageRun d t input ∧
  gen.setupGenerationPeak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
  gen.setupWindowPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 17 * 2 ^ k * (k + s + v + 16) ∧
  gen.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  gen.selectedWordPeak = max run.selectedWordPeak gen.setupWindowPeak ∧
  run.previous = generalFloorParameterDefectStageRun d t input ∧
  run.logScalarPeak ≤ (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  run.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  run.selectedWordPeak = max stage.selectedWordPeak run.logWindowPeak ∧
  stage.previous = generalFloorParameterSetupLiveRun d t input ∧
  stage.defectPrimitivePeak ≤ (2 : ℕ) ^ 31 * (k + s + v + 16) ^ 2 ∧
  stage.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) ∧
  stage.selectedWordPeak = max setup.fftSetupWordPeak stage.defectWindowPeak ∧
  setup.previous = generalFloorParameterFFTPrimitiveRun d t input ∧
  setup.setupCharge = (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge ∧
  setup.setupWords = gaussianOuterSetupWords (gaussianOuterSetupScan (gaussianParameterScan d t).value).value ∧
  setup.fftSetupWordPeak = prim.fftWordPeak + setup.setupWords ∧
  setup.fftSetupWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) ∧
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
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge + setup.setupCharge ≤
      (2 : ℕ) ^ 116 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_setup_generation_certificate
#print axioms gaussian_setup_generation_certificate

-- First FFT: actual paid padding and actual paid table feed the new interpreter.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedSetupGenerationRun d p source).previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = (gaussianFFTPrimitiveLivePositive w.firstDen p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous
      ((gaussianBoundaryPad d w.count source).values.cast w.count_eq)).previous.previous := rfl

-- The new third FFT consumes the actual second FFT's half-bin values.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedSetupGenerationRun d p source).previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.third = (gaussianFFTPrimitiveLivePositive w.halfDen p.k
      (gaussianScanFFTStorage p.half p.k).previous.previous
      (gaussianBinaryHalfBins p.k stages.second.binary.run.values).values).previous.previous := rfl
-- The last FFT consumes the actual split array and its own paid table.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedSetupGenerationRun d p source).previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = (gaussianFFTPrimitiveLive w.lastDen p.k
      (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianControlledSplitArray p.half w.splitBound p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.values).previous.previous := rfl
-- Second FFT: the new first result actually supplies defect conversion and log.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedSetupGenerationRun d p source).previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    let setup := gaussianBinaryDefectSetup p.first p.s
    let defectRuns := stages.first.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
    let defects := defectRuns.map (fun z => z.previous)
    let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
    let logs := gaussianLogArrayLive w.logScale p.log (inputs.map (fun z => z.value))
    stages.second = (gaussianFFTPrimitiveLive w.logDen p.k
      (gaussianScanFFTStorage p.log p.k).previous.previous logs.previous.values).previous.previous := rfl

example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterSetupGenerationRun 0 t input).previous = generalFloorParameterLogStageRun 0 t input :=
  gaussian_parameter_setup_generation_previous 0 t input
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedSetupGenerationRun d p source).setupWindowPeak =
      gaussianVectorFootprint source + (gaussianOuterSetupLifetime p).peak := rfl
end Qatlib.Tests.QSPSetupGenerationRegression

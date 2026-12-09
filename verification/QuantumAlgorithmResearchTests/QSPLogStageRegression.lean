import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogStageCertificate
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPLogStageRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G377: complete frozen proposition.
example : ∀ (e b m : ℕ) (us : Vector ℕ m),
  (gaussianLogArrayLive e b us).previous = gaussianScanLogArray e b us ∧
  (∀ T W : ℕ, (∀ j : Fin m, gaussianLogTerms e us[j.val] (b + 2) ≤ T ∧ GaussianLogWorkBounded e us[j.val] b W) →
    (gaussianLogArrayLive e b us).peak ≤ 16 * (T + 1) * (W + 16) + 32768 * (W + 16) ^ 2) :=
  gaussian_log_array_live_certificate
#print axioms gaussian_log_array_live_certificate

-- G378: complete frozen proposition.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedLogStageRun d p source).previous = generalFloorPreparedDefectStageRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterLogStageRun d t input).previous = generalFloorParameterDefectStageRun d t input) :=
  gaussian_log_stage_records
#print axioms gaussian_log_stage_records

-- G379: complete frozen proposition.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    let r := generalFloorPreparedLogStageRun d p source
    max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
    r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let r := generalFloorParameterLogStageRun d t input
    max r.previous.selectedWordPeak r.logScalarPeak ≤ r.selectedWordPeak ∧
    r.selectedWordPeak ≤ r.previous.selectedWordPeak + r.logScalarPeak) :=
  gaussian_log_stage_envelopes
#print axioms gaussian_log_stage_envelopes

-- G380: complete frozen proposition.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterLogStageRun d t input
  r.logScalarPeak ≤ (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  r.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 :=
  gaussian_parameter_log_stage_bounds
#print axioms gaussian_parameter_log_stage_bounds

-- G381: complete frozen proposition.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let run := generalFloorParameterLogStageRun d t input
  let stage := run.previous
  let setup := stage.previous
  let prim := setup.previous
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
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
  gaussian_parameter_log_stage_certificate
#print axioms gaussian_parameter_log_stage_certificate

-- First FFT: actual paid padding and actual paid table feed the new interpreter.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupScan p).value
    let r := (generalFloorPreparedLogStageRun d p source).previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = (gaussianFFTPrimitiveLivePositive w.firstDen p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous
      ((gaussianBoundaryPad d w.count source).values.cast w.count_eq)).previous.previous := rfl

-- The new third FFT consumes the actual second FFT's half-bin values.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupScan p).value
    let r := (generalFloorPreparedLogStageRun d p source).previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.third = (gaussianFFTPrimitiveLivePositive w.halfDen p.k
      (gaussianScanFFTStorage p.half p.k).previous.previous
      (gaussianBinaryHalfBins p.k stages.second.binary.run.values).values).previous.previous := rfl
-- The last FFT consumes the actual split array and its own paid table.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupScan p).value
    let r := (generalFloorPreparedLogStageRun d p source).previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = (gaussianFFTPrimitiveLive w.lastDen p.k
      (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianControlledSplitArray p.half w.splitBound p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.values).previous.previous := rfl
-- Second FFT: the new first result actually supplies defect conversion and log.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupScan p).value
    let r := (generalFloorPreparedLogStageRun d p source).previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    let setup := gaussianBinaryDefectSetup p.first p.s
    let defectRuns := stages.first.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
    let defects := defectRuns.map (fun z => z.previous)
    let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
    let logs := gaussianLogArrayLive w.logScale p.log (inputs.map (fun z => z.value))
    stages.second = (gaussianFFTPrimitiveLive w.logDen p.k
      (gaussianScanFFTStorage p.log p.k).previous.previous logs.previous.values).previous.previous := rfl

example (e b : ℕ) : (gaussianLogArrayLive e b (#v[] : Vector ℕ 0)).peak = 0 := by
  simp [gaussianLogArrayLive]
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterLogStageRun d t input
    r.selectedWordPeak = max r.previous.selectedWordPeak r.logWindowPeak := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterLogStageRun 0 t input).previous = generalFloorParameterDefectStageRun 0 t input :=
  gaussian_parameter_log_stage_previous 0 t input
end Qatlib.Tests.QSPLogStageRegression

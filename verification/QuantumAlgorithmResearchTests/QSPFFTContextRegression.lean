import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContextPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPFFTContextRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G323: exact frozen type, not a narrowed specialization.
example : ∀ (d b : ℕ) (input : GaussianDyadicArray d),
  gaussianVectorFootprint (gaussianBinarySourceArray d b input).values ≤
    gaussianArrayPayload input + 2 * (d + 1) * b + (d + 1).size + 1 :=
  gaussian_fft_context_source_bound
#print axioms gaussian_fft_context_source_bound

-- G324: exact frozen type, not a narrowed specialization.
example : ∀ (n b s : ℕ) (xs : Vector GaussianDyadicScalar n),
  let ds := xs.map (gaussianIntegerDefect b s)
  gaussianIntVectorFootprint ds ≤ 4 * gaussianVectorFootprint xs + n * (2 * b + s + 8) ∧
  gaussianNatVectorFootprint (ds.map Int.toNat) ≤ gaussianIntVectorFootprint ds :=
  gaussian_fft_context_defect_buffers
#print axioms gaussian_fft_context_defect_buffers

-- G325: exact frozen type, not a narrowed specialization.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedFFTContextRun d p source).previous = generalFloorPreparedFFTLifetimeRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterFFTContextRun d t input).previous = generalFloorParameterFFTLifetimeRun d t input) :=
  gaussian_fft_context_records
#print axioms gaussian_fft_context_records

-- G326: exact frozen type, not a narrowed specialization.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  let r := generalFloorPreparedFFTContextRun d p source
  let tables := gaussianFourStoredTableFootprint p
  tables + gaussianVectorFootprint source + r.previous.fftVectorPeak ≤ r.fftContextPeak ∧
  r.fftContextPeak ≤ tables + gaussianVectorFootprint source +
    20 * r.previous.fftVectorPeak + 3 * 2 ^ p.k * (2 * p.first + p.s + 8) :=
  gaussian_prepared_fft_context_envelope
#print axioms gaussian_prepared_fft_context_envelope

-- G327: exact frozen type, not a narrowed specialization.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterFFTContextRun d t input).fftContextPeak ≤
    2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) :=
  gaussian_parameter_fft_context_peak
#print axioms gaussian_parameter_fft_context_peak

-- G328: exact frozen type, not a narrowed specialization.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let ctx := generalFloorParameterFFTContextRun d t input
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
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
  gaussian_parameter_fft_context_certificate
#print axioms gaussian_parameter_fft_context_certificate

-- Completed top-level buffers stay resident; future results are not charged early.
example : gaussianFFTContextPeak 10 20 1 2 3 4 5 6 7 8 9 100 200 300 400 = 479 := by decide
-- Sequential peaks use max, not the sum of four FFT peaks.
example : gaussianFFTContextPeak 0 0 0 0 0 0 0 0 0 0 0 100 200 300 400 = 400 := by decide
example : gaussianIntVectorFootprint (#v[] : Vector ℤ 0) = 1 := by simp [gaussianIntVectorFootprint]
example : gaussianNatVectorFootprint (#v[] : Vector ℕ 0) = 1 := by simp [gaussianNatVectorFootprint]

-- The original coefficient array stays live during the newly measured execution.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gaussianParameterScan d t).value
    let src := gaussianBinarySourceArray d p.first input
    (generalFloorParameterFFTContextRun d t input).fftContextPeak =
      input.precision.size + gaussianVectorFootprint input.coefficients +
        (generalFloorPreparedFFTContextRun d p src.values).fftContextPeak := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterFFTContextRun 0 t input).previous = generalFloorParameterFFTLifetimeRun 0 t input :=
  gaussian_parameter_fft_context_previous 0 t input

-- First FFT: actual paid padding and actual paid table feed the new interpreter.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTContextRun d p source).previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = (gaussianFFTLifetimePositive (2 ^ p.first) p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous
      (gaussianBoundaryPad d (2 ^ p.k) source).values).previous := rfl

-- The new third FFT consumes the actual second FFT's half-bin values.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTContextRun d p source).previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.third = (gaussianFFTLifetimePositive (2 ^ p.half) p.k
      (gaussianScanFFTStorage p.half p.k).previous.previous
      (gaussianBinaryHalfBins p.k stages.second.binary.run.values).values).previous := rfl
-- The last FFT consumes the actual split array and its own paid table.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTContextRun d p source).previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = (gaussianFFTLifetime (2 ^ p.last) p.k
      (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianControlledSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.values).previous := rfl
-- Second FFT: the new first result actually supplies defect conversion and log.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := (generalFloorPreparedFFTContextRun d p source).previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    let setup := gaussianBinaryDefectSetup p.first p.s
    let defects := stages.first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
    let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
    let logs := gaussianScanLogArray (2 * p.first + p.s) p.log (inputs.map (fun z => z.value))
    stages.second = (gaussianFFTLifetime (2 ^ p.log) p.k
      (gaussianScanFFTStorage p.log p.k).previous.previous logs.values).previous := rfl

end Qatlib.Tests.QSPFFTContextRegression

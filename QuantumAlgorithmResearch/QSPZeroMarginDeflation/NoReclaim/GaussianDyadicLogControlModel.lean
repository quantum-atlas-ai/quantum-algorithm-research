module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipelineModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The scanned log array is executed inside the four controlled FFTs.
Old producers occur only as proof references. Extra input materialization and
shared log-exponent generation are paid; table/split kernels, public parameter
selection and peak lifetime are still separate scopes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

/-- Extra natural-array writes and indexed copying. The signed-to-natural
conversion is already paid by the executed binary defect primitive. -/
def gaussianLogInputCharge (k : ℕ) (us : Vector ℕ (2 ^ k)) : ℕ :=
  8 * (k + 1) + ∑ j : Fin (2 ^ k), 8 * (k + us[j.val].size + 2)

/-- Generate the shared log exponent through two scans; execute each scalar
log once and retain its returned values. The input-array fee is additional. -/
def gaussianControlLogArray (first s b k : ℕ) (us : Vector ℕ (2 ^ k)) : GaussianScanLogArrayRun (2 ^ k) :=
  let twice := gaussianScanNatAdd first first
  let exponent := gaussianScanNatAdd twice.value s
  let logs := gaussianScanLogArray exponent.value b us
  ⟨logs.values, twice.charge + exponent.charge + gaussianLogInputCharge k us + logs.charge⟩

structure GaussianLogControlStages (d k : ℕ) where
  previous : GaussianFFTControlStages d k
  logCharge : ℕ

/-- Four actual FFTs, with the second consuming the new log array directly.
There is no execution of a reference log or a reference pipeline. -/
def generalFloorPreparedLogControlRun (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    GaussianLogControlStages d k :=
  let P := gaussianOptimizedPrecisions k s v
  let t1 := gaussianFFTDirectStorage P.first k
  let t2 := gaussianFFTDirectStorage P.log k
  let t3 := gaussianFFTDirectStorage P.half k
  let t4 := gaussianFFTDirectStorage P.last k
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let first := gaussianFFTControlPositive (2 ^ P.first) k t1 padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let us := defects.map (fun r => r.value.toNat)
  let logs := gaussianControlLogArray P.first s P.log k us
  let second := gaussianFFTControl (2 ^ P.log) k t2 logs.values
  let bins := gaussianBinaryHalfBins k second.binary.run.values
  let third := gaussianFFTControlPositive (2 ^ P.half) k t3 bins.values
  let samples := third.binary.run.values.map (fun z => gaussianOptimizedSplitCore P.half z (s + 2) P.last)
  let sampleValues := samples.map (fun r => r.value)
  let fourth := gaussianFFTControl (2 ^ P.last) k t4 sampleValues
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logs.values[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩, logs.charge⟩

structure GaussianLogControlFiniteRun (d : ℕ) where
  previous : GaussianFFTControlFiniteRun d
  logCharge : ℕ

/-- Source conversion, scanned logs, FFTs and direct output extraction are
from one run; only the d+1 output pairs and scalar fees leave the wrapper. -/
def generalFloorLogControlFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) : GaussianLogControlFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedLogControlRun d k s v source.values
  let erased := gaussianFFTControlErase r.previous
  let out := gaussianBinaryExtract d k (P.last + k) r.previous.fourth.binary.run.values
  ⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.previous.pointCharge, out.charge⟩,
    gaussianFFTControlStageCharge r.previous⟩, r.logCharge⟩

/-- Selected scopes only: source, FFT numerical/structural, pointwise, output
and actual log/array scans. This is not yet the whole QSP bit cost. -/
def gaussianLogControlSelectedCharge {d : ℕ} (r : GaussianLogControlFiniteRun d) : ℕ :=
  r.previous.previous.sourceCharge + r.previous.previous.fftCharge +
    r.previous.previous.pointCharge + r.previous.previous.outputCharge + r.previous.controlCharge + r.logCharge

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicLogControlModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSplitScanModel
set_option backward.isDefEq.respectTransparency false
/-! The same four controlled FFTs now consume scanned tables and complete
scanned split exponentials. Fees still exclude the public selector, remaining
global scheduling and storage lifetime; this is not a host timing theorem. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

structure GaussianNumericalScanStages (d k : ℕ) where
  previous : GaussianLogControlStages d k
  splitCharge : ℕ
  tableCharge : ℕ

/-- All nonlinear samples and all four stored tables execute through scanned
primitives. No old pipeline or old scalar kernel runs alongside them. -/
def generalFloorPreparedNumericalScanRun (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianNumericalScanStages d k :=
  let P := gaussianOptimizedPrecisions k s v
  let t1 := gaussianScanDirectStorage P.first k
  let t2 := gaussianScanDirectStorage P.log k
  let t3 := gaussianScanDirectStorage P.half k
  let t4 := gaussianScanDirectStorage P.last k
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let first := gaussianFFTControlPositive (2 ^ P.first) k t1.table padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let us := defects.map (fun r => r.value.toNat)
  let logs := gaussianControlLogArray P.first s P.log k us
  let second := gaussianFFTControl (2 ^ P.log) k t2.table logs.values
  let bins := gaussianBinaryHalfBins k second.binary.run.values
  let third := gaussianFFTControlPositive (2 ^ P.half) k t3.table bins.values
  let bound := gaussianScanNatAdd s 2
  let samples := third.binary.run.values.map (fun z => gaussianScanSplitExp P.half z bound.value P.last)
  let sampleValues := samples.map (fun r => r.value)
  let fourth := gaussianFFTControl (2 ^ P.last) k t4.table sampleValues
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logs.values[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  let split := bound.charge + 8 * (k + P.half.size + P.last.size + bound.value.size + 16) +
    ∑ j : Fin (2 ^ k), (samples[j.val].charge + gaussianFFTMoveCharge k third.binary.run.values[j.val] +
      gaussianFFTMoveCharge k samples[j.val].value)
  ⟨⟨⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩, logs.charge⟩,
    split, t1.charge + t2.charge + t3.charge + t4.charge⟩

structure GaussianNumericalScanFiniteRun (d : ℕ) where
  previous : GaussianLogControlFiniteRun d
  splitCharge : ℕ
  tableCharge : ℕ

/-- Raw explicit input, internally sufficient grid and one numerical execution.
Only the d+1 output pairs and scalar receipts leave this wrapper. -/
def generalFloorNumericalScanFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianNumericalScanFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedNumericalScanRun d k s v source.values
  let stage := r.previous.previous
  let erased := gaussianFFTControlErase stage
  let out := gaussianBinaryExtract d k (P.last + k) stage.fourth.binary.run.values
  ⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, stage.pointCharge, out.charge⟩,
    gaussianFFTControlStageCharge stage⟩, r.previous.logCharge⟩, r.splitCharge, r.tableCharge⟩

/-- All currently selected source/numerical/FFT structure/output scans. -/
def gaussianNumericalSelectedCharge {d : ℕ} (r : GaussianNumericalScanFiniteRun d) : ℕ :=
  gaussianLogControlSelectedCharge r.previous + r.splitCharge + r.tableCharge

def gaussianNumericalScanOutput {d : ℕ} (r : GaussianNumericalScanFiniteRun d) : GaussianDyadicArray d :=
  r.previous.previous.previous.output

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlPipelineModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The scan log actually feeds the second controlled FFT. The original
source, FFT, pointwise, extraction and structural fees are retained; the new
fee additionally charges integer-to-natural conversion, its vector copies,
and the complete scan-log array. No reference producer executes alongside.
Tables, split exponentials, parameter selection and peak storage remain
outside the selected scan-cost scope. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianLogControlStages (d k : ℕ) where
  stages : GaussianFFTControlStages d k
  logCharge : ℕ

/-- Each signed defect is converted once, then the one stored log vector is
passed to the second transform. Conversion reads, writes and indices are paid. -/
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
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray (2 * P.first + s) P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second := gaussianFFTControl (2 ^ P.log) k t2 logValues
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
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩, inputCharge + logs.charge⟩


structure GaussianLogControlFiniteRun (d : ℕ) where
  previous : GaussianFFTControlFiniteRun d
  logCharge : ℕ

/-- Return the same public finite output, with all prior fee fields and the
new log/conversion fee from this one execution. -/
def generalFloorLogControlFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) : GaussianLogControlFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedLogControlRun d k s v source.values
  let erased := gaussianFFTControlErase r.stages
  let out := gaussianBinaryExtract d k (P.last + k) r.stages.fourth.binary.run.values
  ⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.stages.pointCharge, out.charge⟩,
    gaussianFFTControlStageCharge r.stages⟩, r.logCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

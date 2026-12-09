import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegrationModel
set_option backward.isDefEq.respectTransparency false
/-! The loop-scan split output actually feeds the fourth controlled FFT.
The new charge covers the four exp loops and array boundary scans, not
local parameters, exp tails, pi/reduction/clamp/product/shift or peak storage.
All earlier source/FFT/pointwise/output/log fees remain separate fields. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Each split runs once; only its numerical pair is copied to the FFT array.
The copy allowance reads scalar inputs/outputs, parameters and cell indices. -/
def gaussianLoopScanSplitArray (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) : GaussianScanLogArrayRun m :=
  let runs := xs.map (fun x => gaussianLoopScanSplitCore a x B b)
  ⟨runs.map (fun r => r.value.value), a.size + B.size + b.size + m.size + 8 +
    ∑ j : Fin m, (runs[j.val].charge + 8 * (j.val.size + a.size + B.size + b.size +
      xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size +
      runs[j.val].value.value.1.natAbs.size + runs[j.val].value.value.2.natAbs.size + 8))⟩

structure GaussianSplitControlStages (d k : ℕ) where
  previous : GaussianLogControlStages d k
  splitCharge : ℕ

/-- Both the charged log and charged split vectors feed their actual FFTs.
No complete reference producer is run to supply values or old fee fields. -/
def generalFloorPreparedSplitControlRun (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianSplitControlStages d k :=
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
  let samples := gaussianLoopScanSplitArray P.half (s + 2) P.last third.binary.run.values
  let sampleValues := samples.values
  let fourth := gaussianFFTControl (2 ^ P.last) k t4 sampleValues
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨⟨first, second, third, fourth, output,
      setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
      inputCharge + logs.charge⟩, samples.charge⟩

structure GaussianSplitControlFiniteRun (d : ℕ) where
  previous : GaussianLogControlFiniteRun d
  splitCharge : ℕ

/-- Original finite input and sufficient grid, with the new split vector.
Only the declared selected scope is charged, not the entire implementation. -/
def generalFloorSplitControlFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianSplitControlFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedSplitControlRun d k s v source.values
  let erased := gaussianFFTControlErase r.previous.stages
  let out := gaussianBinaryExtract d k (P.last + k) r.previous.stages.fourth.binary.run.values
  ⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.previous.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge r.previous.stages⟩, r.previous.logCharge⟩, r.splitCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

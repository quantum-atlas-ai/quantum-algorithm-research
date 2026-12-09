module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryOutputModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! All four transforms use explicit arrays and their structural interpreter.
The source/defect/half/output scopes are retained. Initial FFT denominators and
three boundary vector preparations are also charged here. Table/log/split
construction, parameter selection and peak storage remain separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianFFTControlStages (d k : ℕ) where
  first : GaussianFFTControlRun k
  second : GaussianFFTControlRun k
  third : GaussianFFTControlRun k
  fourth : GaussianFFTControlRun k
  output : GaussianDyadicInput d
  pointCharge : ℕ
  prepareCharge : ℕ

/-- Erasure keeps every original stage and numerical/pointwise charge. -/
def gaussianFFTControlErase {d k : ℕ} (r : GaussianFFTControlStages d k) : GaussianBinaryPointwiseKernel d k :=
  ⟨⟨r.first.binary, r.second.binary, r.third.binary, r.fourth.binary, r.output,
    r.first.binary.charge + r.second.binary.charge + r.third.binary.charge + r.fourth.binary.charge⟩, r.pointCharge⟩

def gaussianFFTControlStageCharge {d k : ℕ} (r : GaussianFFTControlStages d k) : ℕ :=
  r.first.controlCharge + r.second.controlCharge + r.third.controlCharge + r.fourth.controlCharge + r.prepareCharge

/-- The vectors actually passed to the recursive calls are explicit values.
No original FFT runs alongside this producer, even for a fee calculation. -/
def generalFloorPreparedControlRun (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    GaussianFFTControlStages d k :=
  let P := gaussianOptimizedPrecisions k s v
  let t1 := gaussianFFTDirectStorage P.first k
  let t2 := gaussianFFTDirectStorage P.log k
  let t3 := gaussianFFTDirectStorage P.half k
  let t4 := gaussianFFTDirectStorage P.last k
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let first := gaussianFFTControlPositive (2 ^ P.first) k t1 padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let logs := defects.map (fun z => gaussianCountedIntegerLog (2 * P.first + s) z.value.toNat P.log)
  let logValues := logs.map (fun r => r.value)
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
  ⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩

structure GaussianFFTControlFiniteRun (d : ℕ) where
  previous : GaussianBinaryOutputFiniteRun d
  controlCharge : ℕ

/-- Only the explicit output and scalar fees leave this public wrapper. -/
def generalFloorFFTControlFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) : GaussianFFTControlFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let r := generalFloorPreparedControlRun d k s v source.values
  let erased := gaussianFFTControlErase r
  let out := gaussianBinaryExtract d k (P.last + k) r.fourth.binary.run.values
  ⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.pointCharge, out.charge⟩,
    gaussianFFTControlStageCharge r⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

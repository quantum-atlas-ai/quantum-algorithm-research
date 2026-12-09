module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipelineModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! One actual source conversion feeds the four binary FFTs. The shared
prepared producer never calls the original conversion or a reference producer.
The fee is restricted to source scans and FFT numerical arithmetic; other
stages, FFT access/control, and peak storage retain their separate obligations. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The original four-stage body, with explicit already-converted data. -/
def generalFloorPreparedBinaryRun (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianBinaryKernelRun d k :=
  let P := gaussianOptimizedPrecisions k s v
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let first := gaussianBinaryPositiveFFT (2 ^ P.first) k t1.table
    (fun j => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let logs := first.run.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianBinaryFFT (2 ^ P.log) k t2.table (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.run.values
  let third := gaussianBinaryPositiveFFT (2 ^ P.half) k t3.table (fun j => bins[j.val])
  let samples := third.run.values.map (fun z => gaussianOptimizedSplitCore P.half z (s + 2) P.last)
  let fourth := gaussianBinaryFFT (2 ^ P.last) k t4.table (fun j => samples[j.val].value)
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨first, second, third, fourth, output, first.charge + second.charge + third.charge + fourth.charge⟩

structure GaussianBinaryJoinedRun (d k : ℕ) where
  source : GaussianSourceArrayRun d
  kernel : GaussianBinaryKernelRun d k
  charge : ℕ

/-- Convert once, feed that exact stored vector to the first FFT, and read
both costs from the executions which actually produced the returned values. -/
def generalFloorBinaryJoinedRun (d k s v : ℕ) (input : GaussianDyadicArray d) :
    GaussianBinaryJoinedRun d k :=
  let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
  let kernel := generalFloorPreparedBinaryRun d k s v source.values
  ⟨source, kernel, source.charge + kernel.fftCharge⟩

/-- Only d+1 pairs and two scalar costs are retained in this public result.
This is not a claim about peak live data during its computation. -/
structure GaussianBinaryFiniteRun (d : ℕ) where
  output : GaussianDyadicArray d
  sourceCharge : ℕ
  fftCharge : ℕ

/-- Same sufficient grid and original finite input, now with the actual
binary source stage joined to all four actual binary FFT stages. -/
def generalFloorBinaryJoinedFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianBinaryFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryJoinedRun d k s v input
  ⟨gaussianArrayMaterialize r.kernel.output, r.source.charge, r.kernel.fftCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

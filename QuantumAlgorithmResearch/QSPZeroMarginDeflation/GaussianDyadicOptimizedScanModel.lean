module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipelineModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! One execution combines the actual encoded-source conversion and binary
FFT numerical backends. Its charge is their declared scan fee, not total time.
Table/log/split operations, FFT denominator powers, control/access/copies,
allocation and retained-stage lifetime remain separate scopes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianOptimizedSourceKernelRun (d k : ℕ) where
  source : GaussianSourceArrayRun d
  kernel : GaussianBinaryKernelRun d k
  charge : ℕ

/-- Materialize and charge the source once, then read these actual values in
all four binary FFT stages. No old source or benchmark FFT is executed alongside
this run. The unchanged finite tables/log/split calls are outside this fee. -/
def generalFloorOptimizedSourceKernelRun (d k s v : ℕ) (input : GaussianDyadicArray d) :
    GaussianOptimizedSourceKernelRun d k :=
  let P := gaussianOptimizedPrecisions k s v
  let source := gaussianBinarySourceArray d P.first input
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let first := gaussianBinaryPositiveFFT (2 ^ P.first) k t1.table
    (fun j => if h : j.val < d + 1 then source.values[j.val] else (0, 0))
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
  let fftCharge := first.charge + second.charge + third.charge + fourth.charge
  ⟨source, ⟨first, second, third, fourth, output, fftCharge⟩, source.charge + fftCharge⟩

/-- The same internal sufficient grid as the certified finite producer.
The returned record retains stages; output materialization is not peak space. -/
def generalFloorOptimizedSourceFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianOptimizedSourceKernelRun d (gaussianSqrtGrid d (t + 5)) :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  generalFloorOptimizedSourceKernelRun d k s v input

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

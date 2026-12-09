module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResourceModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Replace all four FFT numerical backends in the optimized pipeline.
Tables/log/split kernels remain unchanged and are outside fftCharge. The final
array materializes only the requested coefficients; peak memory is not claimed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianBinaryKernelRun (d k : ℕ) where
  first : GaussianBinaryFFTRun k
  second : GaussianBinaryFFTRun k
  third : GaussianBinaryFFTRun k
  fourth : GaussianBinaryFFTRun k
  output : GaussianDyadicInput d
  fftCharge : ℕ

/-- One shared execution, with all FFT multiplications/divisions interpreted
by the binary kernels. No benchmark FFT is executed alongside the new one. -/
def generalFloorBinaryKernelRun (d k s v : ℕ) (input : GaussianDyadicInput d) :
    GaussianBinaryKernelRun d k :=
  let P := gaussianOptimizedPrecisions k s v
  let x := gaussianShortShiftReencode input P.first
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let first := gaussianBinaryPositiveFFT (2 ^ P.first) k t1.table
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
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

/-- Actual four-FFT binary producer from explicit data and an internal grid. -/
def gaussianBinaryArrayOutput (d t : ℕ) (input : GaussianDyadicArray d) : GaussianDyadicArray d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  gaussianArrayMaterialize (generalFloorBinaryKernelRun d k s v (gaussianArrayInput input)).output

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

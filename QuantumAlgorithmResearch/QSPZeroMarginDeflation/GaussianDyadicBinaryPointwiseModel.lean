module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryJoinedModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Executed defect primitives and half-spectrum assembly with declared scan
fees. Defect powers are shared across samples. These fees do not include the
log/split/table kernels, FFT addressing, complete driver control or peak heap. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianBinaryDefectSetup where
  scale : ℤ
  dc : ℤ
  charge : ℕ

/-- Writing each power costs exponent+1; the addition and exponent arithmetic
have explicit scan allowances. This is a bit-writing model, not host pow timing. -/
def gaussianBinaryDefectSetup (b s : ℕ) : GaussianBinaryDefectSetup :=
  let scale := (2 : ℤ) ^ s
  let high := (2 : ℤ) ^ (2 * b + s)
  let low := (2 : ℤ) ^ (2 * b)
  ⟨scale, high + low, (s + 1) + (2 * b + s + 1) + (2 * b + 1) +
    2 * (max high.natAbs.size low.natAbs.size + 1) + 8 * (b.size + s.size + 1)⟩

/-- Same binary square and scale executions; the last scan pays the later
toNat copy, including a negative defect's zero result. No positivity assumed. -/
def gaussianBinaryDefectCore (scale dc : ℤ) (x : GaussianDyadicScalar) : GaussianSourceScalarRun :=
  let re := gaussianSignedMul x.1 x.1
  let im := gaussianSignedMul x.2 x.2
  let sum := re.value + im.value
  let scaled := gaussianSignedMul scale sum
  let value := dc - scaled.value
  ⟨value, re.charge + im.charge + scaled.charge +
    2 * (max re.value.natAbs.size im.value.natAbs.size + 1) +
    2 * (max dc.natAbs.size scaled.value.natAbs.size + 1) + value.natAbs.size + 1⟩

/-- Each entry is read explicitly, even on the cleared-frequency branch.
Read/copy, address/comparison and taken addition costs are distinguished. -/
def gaussianBinaryHalfEntry (k half j : ℕ) (x : GaussianDyadicScalar) : GaussianDyadicScalar × ℕ :=
  let words := x.1.natAbs.size + x.2.natAbs.size + 2
  let base := 2 * words + 8 * (k + 1)
  if j = 0 then (x, base)
  else if j ≤ half then (gaussianScalarAdd x x, base + 2 * words)
  else ((0, 0), base + 2)

structure GaussianBinaryHalfRun (k : ℕ) where
  values : Vector GaussianDyadicScalar (2 ^ k)
  charge : ℕ

/-- The half-grid threshold is formed once, and one recorded entry is
computed per index. Four header scans cover power/shift/length setup. -/
def gaussianBinaryHalfBins (k : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianBinaryHalfRun k :=
  let half := 2 ^ k / 2
  let runs := Vector.ofFn (fun j : Fin (2 ^ k) => gaussianBinaryHalfEntry k half j.val xs[j.val])
  ⟨runs.map Prod.fst, 4 * (k + 1) + (∑ j : Fin (2 ^ k), runs[j.val].2)⟩

structure GaussianBinaryPointwiseKernel (d k : ℕ) where
  kernel : GaussianBinaryKernelRun d k
  pointCharge : ℕ

/-- Source data are already explicit. The actual charged defect/half stages
replace the corresponding operations inside the four-stage producer. -/
def generalFloorPreparedPointwiseRun (d k s v : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianBinaryPointwiseKernel d k :=
  let P := gaussianOptimizedPrecisions k s v
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let first := gaussianBinaryPositiveFFT (2 ^ P.first) k t1.table
    (fun j => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let logs := defects.map (fun z => gaussianCountedIntegerLog (2 * P.first + s) z.value.toNat P.log)
  let second := gaussianBinaryFFT (2 ^ P.log) k t2.table (fun j => logs[j.val].value)
  let bins := gaussianBinaryHalfBins k second.run.values
  let third := gaussianBinaryPositiveFFT (2 ^ P.half) k t3.table (fun j => bins.values[j.val])
  let samples := third.run.values.map (fun z => gaussianOptimizedSplitCore P.half z (s + 2) P.last)
  let fourth := gaussianBinaryFFT (2 ^ P.last) k t4.table (fun j => samples[j.val].value)
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨⟨first, second, third, fourth, output, first.charge + second.charge + third.charge + fourth.charge⟩,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge⟩

structure GaussianBinaryPointwiseRun (d k : ℕ) where
  source : GaussianSourceArrayRun d
  stage : GaussianBinaryPointwiseKernel d k
  charge : ℕ

/-- Source, four FFTs and the two pointwise stages all belong to one run. -/
def generalFloorBinaryPointwiseRun (d k s v : ℕ) (input : GaussianDyadicArray d) :
    GaussianBinaryPointwiseRun d k :=
  let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
  let stage := generalFloorPreparedPointwiseRun d k s v source.values
  ⟨source, stage, source.charge + stage.kernel.fftCharge + stage.pointCharge⟩

structure GaussianBinaryPointwiseFiniteRun (d : ℕ) where
  output : GaussianDyadicArray d
  sourceCharge : ℕ
  fftCharge : ℕ
  pointCharge : ℕ

/-- Materialize only the output pairs; retention is not a peak-space theorem. -/
def generalFloorBinaryPointwiseFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianBinaryPointwiseFiniteRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorBinaryPointwiseRun d k s v input
  ⟨gaussianArrayMaterialize r.stage.kernel.output, r.source.charge,
    r.stage.kernel.fftCharge, r.stage.pointCharge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResourcesModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! One execution of the optimized pipeline retains its actual stages and
named integer arithmetic. Power construction, comparisons, control/indexing,
counter maintenance, allocation and primitive bit implementations are separate.
An integer remainder is recorded separately from an integer division. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianOptimizedSplitCoreRun where
  value : GaussianDyadicScalar
  arithmetic : GaussianFFTArithmetic
  realTerms : ℕ
  phaseTerms : ℕ
  piTerms : ℕ
  reduction : GaussianPhaseReduction
  remainders : ℕ

/-- Keep the same real/phase/pi executions with their integer ledgers.
Eight outer products, two complex add/subs and six divisions are exposed;
the one signed remainder has its own counter. Precision drops are downward. -/
def gaussianOptimizedSplitCore (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianOptimizedSplitCoreRun :=
  let p := gaussianSplitPrecision B b
  let realExp := gaussianCountedIntegerExp a (x.1, 0) B p
  let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
  let r := gaussianPhaseReduction a x.2 pi.value
  let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
  let phaseExp := gaussianCountedIntegerExp (p + 3) (0, angle) 8 (p + 3)
  let phase := gaussianClampPair p
    (gaussianShiftScalar (p + 3) p phaseExp.value.1,
      gaussianShiftScalar (p + 3) p phaseExp.value.2)
  let product := gaussianIntegerMul realExp.value phase
  ⟨(gaussianShiftScalar (p + p) b product.1, gaussianShiftScalar (p + p) b product.2),
    gaussianAddArithmetic (gaussianAddArithmetic realExp.arithmetic
      (gaussianAddArithmetic phaseExp.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
    realExp.terms, phaseExp.terms, pi.arithmetic.additions - 1, r, 1⟩

/-- These records are returned from the same four integer transforms and
finite log/exp/table computations. Retention is not a peak-storage theorem. -/
structure GaussianOptimizedResourceRun (d k : ℕ) where
  source : Fin (d + 1) → GaussianDyadicScalar
  firstTable : GaussianCountedDirectTable k
  logTable : GaussianCountedDirectTable k
  halfTable : GaussianCountedDirectTable k
  lastTable : GaussianCountedDirectTable k
  first : GaussianDyadicFFTRun k
  logs : Vector GaussianCountedLogResult (2 ^ k)
  second : GaussianDyadicFFTRun k
  bins : Vector GaussianDyadicScalar (2 ^ k)
  third : GaussianDyadicFFTRun k
  samples : Vector GaussianOptimizedSplitCoreRun (2 ^ k)
  fourth : GaussianDyadicFFTRun k
  output : GaussianDyadicInput d
  fftArithmetic : GaussianFFTArithmetic
  logArithmetic : GaussianFFTArithmetic
  splitArithmetic : GaussianFFTArithmetic
  tableArithmetic : GaussianFFTArithmetic
  coreArithmetic : GaussianFFTArithmetic
  splitTerms : ℕ
  phaseRemainders : ℕ

/-- Four shared-denominator FFTs, counted fraction-free logs, counted split
exponentials and four materialized direct tables. Source conversion uses the
existing huge-exponent short circuit. All vectors are computed once. -/
def generalFloorOptimizedResourceRun (d k s v : ℕ) (input : GaussianDyadicInput d) :
    GaussianOptimizedResourceRun d k :=
  let P := gaussianOptimizedPrecisions k s v
  let x := gaussianShortShiftReencode input P.first
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1.table
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2.table (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3.table (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianOptimizedSplitCore P.half z (s + 2) P.last)
  let fourth := gaussianSharedFFT ((2 : ℤ) ^ P.last) k t4.table (fun j => samples[j.val].value)
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let fft := gaussianAddArithmetic
    (gaussianAddArithmetic (gaussianFFTArithmetic k first) (gaussianFFTArithmetic k second))
    (gaussianAddArithmetic (gaussianFFTArithmetic k third) (gaussianFFTArithmetic k fourth))
  let logArith : GaussianFFTArithmetic :=
    ⟨∑ j : Fin (2 ^ k), logs[j.val].arithmetic.multiplications,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.additions,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.divisions⟩
  let splitArith : GaussianFFTArithmetic :=
    ⟨∑ j : Fin (2 ^ k), samples[j.val].arithmetic.multiplications,
      ∑ j : Fin (2 ^ k), samples[j.val].arithmetic.additions,
      ∑ j : Fin (2 ^ k), samples[j.val].arithmetic.divisions⟩
  let tables := gaussianAddArithmetic (gaussianAddArithmetic t1.arithmetic t2.arithmetic)
    (gaussianAddArithmetic t3.arithmetic t4.arithmetic)
  ⟨x, t1, t2, t3, t4, first, logs, second, bins, third, samples, fourth, output,
    fft, logArith, splitArith, tables,
    gaussianAddArithmetic tables (gaussianAddArithmetic fft (gaussianAddArithmetic logArith splitArith)),
    (∑ j : Fin (2 ^ k), (samples[j.val].realTerms + samples[j.val].phaseTerms + samples[j.val].piTerms)),
    ∑ j : Fin (2 ^ k), samples[j.val].remainders⟩

/-- All recursive integer FFT data, including products before division. -/
def GaussianOptimizedFourFFTWorkBounded (d k s v : ℕ) (input : GaussianDyadicInput d) (W : ℕ) : Prop :=
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorOptimizedResourceRun d k s v input
  let padded : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then r.source ⟨j.val, h⟩ else (0, 0)
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k r.firstTable.table
    (fun j => gaussianScalarConj (padded j)) (2 ^ W - 1) ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k r.logTable.table
    (fun j => r.logs[j.val].value) (2 ^ W - 1) ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k r.halfTable.table
    (fun j => gaussianScalarConj r.bins[j.val]) (2 ^ W - 1) ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k r.lastTable.table
    (fun j => r.samples[j.val].value) (2 ^ W - 1)

/-- The exposed numerical data of the same new execution: four recursive
FFTs (including their inputs), defect, both log loops, all split scopes and
the four generated tables. Metadata/primitive internals/peak storage are separate. -/
def GaussianOptimizedNumericalWorkBounded (d k s v : ℕ) (input : GaussianDyadicInput d) (W : ℕ) : Prop :=
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorOptimizedResourceRun d k s v input
  GaussianOptimizedFourFFTWorkBounded d k s v input W ∧
  (∀ j : Fin (2 ^ k), ∀ z ∈ gaussianDefectWork P.first s r.first.values[j.val],
    z.natAbs.size ≤ W) ∧
  (∀ j : Fin (2 ^ k), GaussianLogWorkBounded (2 * P.first + s)
    (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat P.log W) ∧
  (∀ j : Fin (2 ^ k), GaussianSplitAllWorkBounded P.half r.third.values[j.val] (s + 2) P.last W) ∧
  (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W)

/-- Execute the retained optimized run from explicit finite coefficient data,
with the same internally chosen sufficient grid and output target as R25.
This record retains stages; materializing its output is a separate operation. -/
def generalFloorOptimizedArrayResourceRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianOptimizedResourceRun d (gaussianSqrtGrid d (t + 5)) :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

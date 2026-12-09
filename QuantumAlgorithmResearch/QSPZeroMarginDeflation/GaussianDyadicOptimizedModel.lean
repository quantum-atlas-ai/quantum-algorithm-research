module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExpModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A separate finite four-FFT producer with real-part based exponential
precision. The old producer and its grid-dependent precision remain available.
Only integers, finite vectors and the existing finite integer kernels execute. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- One guard bit at the last FFT absorbs the split-exp local error of three
ulps. No exponential-size integer is constructed by this selector. -/
def gaussianOptimizedPrecisions (k s v : ℕ) : GaussianFourierPrecisions :=
  let b := 2 * k + v + (k + 1).size + 2 * (s + 1) + 4
  let u := b + 2 * (s + 1) + 3
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  ⟨gaussianFFTPrecision k 1 (s + q + 6), q, q + k + 1, b⟩

/-- The actual first three transforms, with fraction-free integer logarithms
and exact DC half-weight/full Nyquist projection. -/
def generalFloorOptimizedHalfRun (d k s v : ℕ)
    (t1 t2 t3 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let P := gaussianOptimizedPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianIntegerDyadicLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])

/-- Finite split exponentials of this run's third-FFT samples. -/
def generalFloorOptimizedExpSamples (d k s v : ℕ)
    (t1 t2 t3 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : Vector GaussianDyadicScalar (2 ^ k) :=
  let P := gaussianOptimizedPrecisions k s v
  (generalFloorOptimizedHalfRun d k s v t1 t2 t3 x).values.map
    (fun z => gaussianSplitExp P.half z (s + 2) P.last)

/-- The fourth FFT reads the generated split-exp vector at the new precision. -/
def generalFloorOptimizedFourierRun (d k s v : ℕ)
    (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let P := gaussianOptimizedPrecisions k s v
  let samples := generalFloorOptimizedExpSamples d k s v t1 t2 t3 x
  gaussianSharedFFT ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val])

/-- Retain this fourth FFT's first d+1 coefficients, without another rounding. -/
def generalFloorOptimizedOutput (d k s v : ℕ)
    (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicInput d :=
  let P := gaussianOptimizedPrecisions k s v
  let run := generalFloorOptimizedFourierRun d k s v t1 t2 t3 t4 x
  ⟨P.last + k, fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
    fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩

/-- Original finite input, sufficient square-root-tolerance grid, four generated
integer tables and source-exponent short-circuit conversion. -/
def generalFloorOptimizedFiniteOutput (d t : ℕ) (input : GaussianDyadicInput d) :
    GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)

/-- One counted execution retains its split-exp records with the same finite
output. The total counts Taylor/atan terms, not all arithmetic or allocations. -/
structure GaussianOptimizedCountedRun (d k : ℕ) where
  output : GaussianDyadicInput d
  splitRuns : Vector GaussianSplitExpRun (2 ^ k)
  splitTerms : ℕ

/-- Generated data, the new three-stage program, counted split exponentials
and the actual fourth FFT. Term aggregation reads already returned counters. -/
def generalFloorOptimizedCountedRun (d k s v : ℕ) (input : GaussianDyadicInput d) :
    GaussianOptimizedCountedRun d k :=
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  let runs := third.values.map (fun z => gaussianCountedSplitExp P.half z (s + 2) P.last)
  let fourth := gaussianSharedFFT ((2 : ℤ) ^ P.last) k (gaussianDirectTwiddles P.last k)
    (fun j => runs[j.val].value)
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨output, runs, (∑ j : Fin (2 ^ k),
    (runs[j.val].realTerms + runs[j.val].phaseTerms + runs[j.val].piTerms))⟩

/-- Proof-only audit of the new split-exp data: both exp loops and restoration,
both Machin loops, pi combination, reduction and final complex product.
Angle rescaling/phase precision drops, primitive internals and peak storage
are separate scopes; production does not allocate these audit lists. -/
def GaussianOptimizedSplitWorkBounded (d k s v : ℕ) (input : GaussianDyadicInput d) (W : ℕ) : Prop :=
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  let p := gaussianSplitPrecision (s + 2) P.last
  ∀ j : Fin (2 ^ k),
    let x := third.values[j.val]
    let K := p + x.2.natAbs.size + 2
    GaussianExpWorkBounded P.half (x.1, 0) (s + 2) p W ∧
    GaussianExpWorkBounded (p + 3) (0, gaussianReducedAngle P.half x.2 p) 8 (p + 3) W ∧
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianPiWork K, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianPhaseReductionWork P.half K x.2, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianSplitProductWork P.half x (s + 2) P.last, z.natAbs.size ≤ W)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

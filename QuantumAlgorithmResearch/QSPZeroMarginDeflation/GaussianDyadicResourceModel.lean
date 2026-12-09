module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Generator-independent numerical-resource interfaces and a counted direct
integer-table driver. All budgets count named arithmetic data/scopes, not
primitive bit implementations or a runtime peak-memory model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- A table family separates numerical resources from the method generating
its entries. The family itself is executable data, not an accuracy oracle. -/
abbrev GaussianTableFamily := (b k : ℕ) → GaussianTwiddleTable k

/-- Only local twiddle accuracy and numerator bounds; no stage/output
accuracy, resource budget or intermediate certificate is assumed. -/
def GaussianTableFamilyAccurate (T : GaussianTableFamily) : Prop :=
  ∀ (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode b (T b k l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (T b k l j) (2 ^ b)

/-- The same executed stage inputs for any supplied family. This separate
audit description is not evaluated by the driver a second time. -/
def gaussianFamilyLogInputs (T : GaussianTableFamily) (d k s v : ℕ) (input : GaussianDyadicInput d) : Vector ℕ (2 ^ k) :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (T P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)

/-- The same executed stage inputs for any supplied family. This separate
audit description is not evaluated by the driver a second time. -/
def gaussianFamilyExpInputs (T : GaussianTableFamily) (d k s v : ℕ) (input : GaussianDyadicInput d) : Vector GaussianDyadicScalar (2 ^ k) :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (T P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k (T P.log k) (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  (gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k (T P.half k) (fun j => bins[j.val])).values

/-- The full signed integer-log data audit, excluding primitive internals
and loop/counter metadata. No trace is allocated by production execution. -/
def GaussianLogWorkBounded (e u b W : ℕ) : Prop :=
  let n := gaussianLogTerms e u (b + 2)
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ u.size - u) (2 ^ u.size) i, z.size ≤ W) ∧
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 i, z.size ≤ W) ∧
  (∀ z ∈ gaussianIntegerLogWork e u b, z.natAbs.size ≤ W)

/-- Complete exposed integer-exp data, including both loops and final
pre-division numerators; arithmetic primitive internals remain separate. -/
def GaussianExpWorkBounded (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ) : Prop :=
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  let r := gaussianExpIntegerRun x (2 ^ (a + h)) n
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x (2 ^ (a + h)) i, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ i, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianIntegerExpWork a x B b, z.natAbs.size ≤ W)

/-- Audit of the actual counted integer pipeline, rather than a different
generator's samples. All four FFTs use the counted integer log/exp values.
The audit expression is proof-only and never rerun by the production driver. -/
def GaussianNumericalWorkBounded (T : GaussianTableFamily) (d k s v : ℕ)
    (input : GaussianDyadicInput d) (W : ℕ) : Prop :=
  let P := gaussianCompactPrecisions k s v
  let x := gaussianShiftReencode input P.first
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (T P.first k) f
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k (T P.log k) (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k (T P.half k) (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianCountedIntegerExp P.half z (2 ^ k * (s + 1) + 1) P.last)
  (GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k (T P.first k) (fun j => gaussianScalarConj (f j)) (2 ^ W - 1) ∧
   GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k (T P.log k) (fun j => logs[j.val].value) (2 ^ W - 1) ∧
   GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k (T P.half k) (fun j => gaussianScalarConj bins[j.val]) (2 ^ W - 1) ∧
   GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k (T P.last k) (fun j => samples[j.val].value) (2 ^ W - 1)) ∧
  (∀ j : Fin (2 ^ k), ∀ z ∈ gaussianDefectWork P.first s first.values[j.val], z.natAbs.size ≤ W) ∧
  (∀ j : Fin (2 ^ k), GaussianLogWorkBounded (2 * P.first + s)
    (gaussianIntegerDefect P.first s first.values[j.val]).toNat P.log W) ∧
  (∀ j : Fin (2 ^ k), GaussianExpWorkBounded P.half third.values[j.val]
    (2 ^ k * (s + 1) + 1) P.last W)

/-- Shared pi is audited even when the table has no entries (k=0).
Entry audits include angle, exp and precision conversion, not array metadata. -/
def GaussianDirectTableWorkBounded (b k W : ℕ) : Prop :=
  (∀ i : ℕ, i < b + 7 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < b + 7 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianPiWork (b + 4), z.natAbs.size ≤ W) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianDirectPhaseWorkBounded b l.val j.val W)

/-- One uniform budget for generated table and numerical-core data words.
This is neither total storage nor a runtime bit-operation bound. -/
def gaussianJoinedWorkBits (k s v : ℕ) : ℕ := 262144 * (gaussianKernelSize k s v) ^ 3

/-- Results and two scopes of arithmetic from one execution. The named-core
ledger is table generation plus FFT/log/exp, excluding defect, conversion,
powers, signs, indexing/control, counters, allocation and primitive internals. -/
structure GaussianJoinedRun (d : ℕ) where
  kernel : GaussianIntegerKernelsRun d
  tableArithmetic : GaussianFFTArithmetic
  coreArithmetic : GaussianFFTArithmetic

/-- Four materialized counted tables and one integer numerical pipeline.
The table data used by the FFTs and all returned counts share these calls. -/
def generalFloorJoinedRun (d k s v : ℕ) (input : GaussianDyadicInput d) : GaussianJoinedRun d :=
  let P := gaussianCompactPrecisions k s v
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let run := generalFloorIntegerKernelsPipeline d k s v t1.table t2.table t3.table t4.table
    (gaussianShiftReencode input P.first)
  let tables := gaussianAddArithmetic (gaussianAddArithmetic t1.arithmetic t2.arithmetic)
    (gaussianAddArithmetic t3.arithmetic t4.arithmetic)
  ⟨run, tables, gaussianAddArithmetic tables
    (gaussianAddArithmetic run.fftArithmetic (gaussianAddArithmetic run.logArithmetic run.expArithmetic))⟩

/-- The same sufficient grid and accuracy target, now retaining the core
ledger of the executed tables and the numerical pipeline in one result. -/
def generalFloorResourceRun (d t : ℕ) (input : GaussianDyadicInput d) : GaussianJoinedRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  generalFloorJoinedRun d k s (s + (d + 1).size + 2) input

/-- Avoid an enormous denominator when a precision drop already exceeds
numerator magnitude bits. Negative nonzero values round downward to -1,
not toward zero. The old conversion remains the semantic reference. -/
def gaussianShortShiftScalar (e b : ℕ) (n : ℤ) : ℤ :=
  if e ≤ b then n * (2 : ℤ) ^ (b - e)
  else if n.natAbs.size ≤ e - b then (if n < 0 then -1 else 0)
  else n / (2 : ℤ) ^ (e - b)

def gaussianShortShiftReencode {d : ℕ} (input : GaussianDyadicInput d) (b : ℕ) :
    Fin (d + 1) → GaussianDyadicScalar := fun i =>
  (gaussianShortShiftScalar input.precision b (input.realNumerator i),
    gaussianShortShiftScalar input.precision b (input.imagNumerator i))

/-- Only data actually formed by the selected conversion branch. In the
short branch no 2^(e-b) is built; exponent and size inputs are also audited.
The implementation of the remaining small powers is a separate obligation. -/
def gaussianShortShiftWork (e b : ℕ) (n : ℤ) : List ℤ :=
  let initial : List ℤ := [n, (e : ℤ), (b : ℤ), (n.natAbs.size : ℤ)]
  if e ≤ b then initial ++ [((b - e : ℕ) : ℤ), (2 : ℤ) ^ (b - e), gaussianShortShiftScalar e b n]
  else if n.natAbs.size ≤ e - b then initial ++ [((e - b : ℕ) : ℤ), (if n < 0 then -1 else 0)]
  else initial ++ [((e - b : ℕ) : ℤ), (2 : ℤ) ^ (e - b), gaussianShortShiftScalar e b n]

/-- Input-size dependence is in magnitude bits and exponent bit length,
not in the numerical value of an arbitrarily large source exponent. -/
def gaussianSourceWorkBits {d : ℕ} (input : GaussianDyadicInput d) (b : ℕ) : ℕ :=
  (∑ i : Fin (d + 1), ((input.realNumerator i).natAbs.size + (input.imagNumerator i).natAbs.size)) +
    b + input.precision.size + b.size + 4

def GaussianSourceWorkBounded {d : ℕ} (input : GaussianDyadicInput d) (b : ℕ) : Prop :=
  ∀ i : Fin (d + 1),
    (∀ z ∈ gaussianShortShiftWork input.precision b (input.realNumerator i),
      z.natAbs.size ≤ gaussianSourceWorkBits input b) ∧
    (∀ z ∈ gaussianShortShiftWork input.precision b (input.imagNumerator i),
      z.natAbs.size ≤ gaussianSourceWorkBits input b)

/-- Same four counted tables and integer kernels with the short-circuit
source conversion; both data and all existing ledgers are preserved. -/
def generalFloorShortJoinedRun (d k s v : ℕ) (input : GaussianDyadicInput d) : GaussianJoinedRun d :=
  let P := gaussianCompactPrecisions k s v
  let t1 := gaussianCountedDirectTable P.first k
  let t2 := gaussianCountedDirectTable P.log k
  let t3 := gaussianCountedDirectTable P.half k
  let t4 := gaussianCountedDirectTable P.last k
  let run := generalFloorIntegerKernelsPipeline d k s v t1.table t2.table t3.table t4.table
    (gaussianShortShiftReencode input P.first)
  let tables := gaussianAddArithmetic (gaussianAddArithmetic t1.arithmetic t2.arithmetic)
    (gaussianAddArithmetic t3.arithmetic t4.arithmetic)
  ⟨run, tables, gaussianAddArithmetic tables
    (gaussianAddArithmetic run.fftArithmetic (gaussianAddArithmetic run.logArithmetic run.expArithmetic))⟩

def generalFloorShortResourceRun (d t : ℕ) (input : GaussianDyadicInput d) : GaussianJoinedRun d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  generalFloorShortJoinedRun d k s (s + (d + 1).size + 2) input

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

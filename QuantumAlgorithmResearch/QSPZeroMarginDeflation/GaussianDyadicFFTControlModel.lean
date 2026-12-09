module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryFFTModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Explicit array FFT control and copy semantics. Numeric operations use the
existing binary kernels. Structural fees charge indexed array access, integer
copies, routing, radix bookkeeping and local powers. Table construction and
initial denominator construction are outside this FFT call. Scan allowances
are a declared indexed-array model, not host Lean/GMP/GC time or peak storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

abbrev GaussianFFTStoredTable (k : ℕ) := Vector (Array GaussianDyadicScalar) k

def gaussianFFTTableRead {k : ℕ} (t : GaussianFFTStoredTable k) : GaussianTwiddleTable k :=
  fun l j => (t[l.val][j.val]?).getD (0, 0)

def GaussianFFTTableShaped {k : ℕ} (t : GaussianFFTStoredTable k) : Prop :=
  ∀ l : Fin k, t[l.val].size = 2 ^ l.val

def gaussianFFTTableLower {k : ℕ} (t : GaussianFFTStoredTable (k + 1)) : GaussianFFTStoredTable k :=
  Vector.ofFn (fun l : Fin k => t[l.val])

/-- The same shared pi and stored entries as the certified direct tables. -/
def gaussianFFTDirectStorage (b k : ℕ) : GaussianFFTStoredTable k :=
  let pi := gaussianIntegerPi (b + 4)
  Vector.ofFn (fun l : Fin k =>
    (Vector.ofFn (fun j : Fin (2 ^ l.val) => gaussianDirectTwiddle pi b l.val j.val)).toArray)

/-- Eight scans allow indexed read/copy/write, address and loop work.
The integer data and the local index width both contribute. -/
def gaussianFFTMoveCharge (k : ℕ) (x : GaussianDyadicScalar) : ℕ :=
  8 * (x.1.natAbs.size + x.2.natAbs.size + k + 3)

/-- Local header allowance: powers/lengths, table-prefix reference copies,
recursive dispatch and old FFT counters; the denominator is already supplied. -/
def gaussianFFTHeaderCharge (D k : ℕ) : ℕ := 64 * (k + 1) ^ 2 + 8 * (D.size + 1)

/-- Route the upper half with one subtraction, not a general index division. -/
def gaussianFFTRoute (k : ℕ) (j : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  if h : j.val < 2 ^ k then ⟨j.val, h⟩
  else ⟨j.val - 2 ^ k, by have hj := lt_of_lt_of_eq j.isLt (pow_succ (2 : ℕ) k); omega⟩

structure GaussianFFTControlRun (k : ℕ) where
  binary : GaussianBinaryFFTRun k
  controlCharge : ℕ

/-- Explicit input vectors eliminate arbitrary coefficient lookup closures.
Both half-inputs, both children and each complex product are materialized once. -/
def gaussianFFTControl (D : ℕ) : (k : ℕ) → GaussianFFTStoredTable k →
    Vector GaussianDyadicScalar (2 ^ k) → GaussianFFTControlRun k
  | 0, _, xs =>
    ⟨⟨⟨xs, 0, 0⟩, 0⟩, gaussianFFTHeaderCharge D 0 +
      (∑ j : Fin (2 ^ 0), gaussianFFTMoveCharge 0 xs[j.val])⟩
  | k + 1, t, xs =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTControl D k lower ev
    let o := gaussianFFTControl D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianBinaryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.binary.run.values[j.val])
    let values := Vector.ofFn (fun j : Fin (2 ^ (k + 1)) =>
      let i := gaussianFFTRoute k j
      if j.val < 2 ^ k then gaussianScalarAdd e.binary.run.values[i.val] products[i.val].value
      else gaussianScalarSub e.binary.run.values[i.val] products[i.val].value)
    let numeric := e.binary.charge + o.binary.charge +
      (∑ j : Fin (2 ^ k), products[j.val].charge) +
      (∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge
        e.binary.run.values[(gaussianFFTRoute k j).val] products[(gaussianFFTRoute k j).val].value)
    let copies := (∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.binary.run.values[j.val] +
        gaussianFFTMoveCharge (k + 1) products[j.val].value)) +
      (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].value +
        gaussianFFTMoveCharge (k + 1) values[j.val]))
    ⟨⟨⟨values, e.binary.run.products + o.binary.run.products + 2 ^ k,
        e.binary.run.additions + o.binary.run.additions + 2 ^ (k + 1)⟩, numeric⟩,
      e.controlCharge + o.controlCharge + gaussianFFTHeaderCharge D (k + 1) + copies⟩

/-- Conjugated input is stored once; both conjugation passes pay copy/address
scans as well as the old numeric sign-change fees. -/
def gaussianFFTControlPositive (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianFFTControlRun k :=
  let ys := xs.map gaussianScalarConj
  let r := gaussianFFTControl D k t ys
  let values := r.binary.run.values.map gaussianScalarConj
  ⟨⟨⟨values, r.binary.run.products, r.binary.run.additions⟩,
    r.binary.charge + (∑ j : Fin (2 ^ k), (xs[j.val].2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.binary.run.values[j.val].2.natAbs.size + 1))⟩,
    r.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
      (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.binary.run.values[j.val])⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

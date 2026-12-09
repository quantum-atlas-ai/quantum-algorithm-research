module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTControlModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A declared sequential residency interpretation of the actual FFT vector
slots. Each slot counts signed integer data and a length header. Parent
inputs stay live; one child completes before the next. Child temporaries
are released on return. Aliased slots are conservatively counted separately.
Tables, scalar primitive scratch, counters, fee metadata, pointers, allocator
capacity and host GC are excluded: this is not whole-program peak memory. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianVectorFootprint {n : ℕ} (xs : Vector GaussianDyadicScalar n) : ℕ :=
  n.size + 1 + ∑ j : Fin n, (xs[j.val].1.natAbs.size + xs[j.val].2.natAbs.size + 2)

def gaussianFFTLiveMerge (xs ev od e o products out ep op : ℕ) : ℕ :=
  let held := xs + ev + od
  max (held + ep) (max (held + e + op) (held + e + o + products + out))

structure GaussianFFTLifetimeRun (k : ℕ) where
  previous : GaussianFFTControlRun k
  peak : ℕ

def gaussianFFTLifetime (D : ℕ) : (k : ℕ) → GaussianFFTStoredTable k →
    Vector GaussianDyadicScalar (2 ^ k) → GaussianFFTLifetimeRun k
  | 0, _, xs =>
    ⟨⟨⟨⟨xs, 0, 0⟩, 0⟩, gaussianFFTHeaderCharge D 0 +
      (∑ j : Fin (2 ^ 0), gaussianFFTMoveCharge 0 xs[j.val])⟩, gaussianVectorFootprint xs⟩
  | k + 1, t, xs =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTLifetime D k lower ev
    let o := gaussianFFTLifetime D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianBinaryComplexMul D (gaussianFFTTableRead t (Fin.last k) j) o.previous.binary.run.values[j.val])
    let values := Vector.ofFn (fun j : Fin (2 ^ (k + 1)) =>
      let i := gaussianFFTRoute k j
      if j.val < 2 ^ k then gaussianScalarAdd e.previous.binary.run.values[i.val] products[i.val].value
      else gaussianScalarSub e.previous.binary.run.values[i.val] products[i.val].value)
    let numeric := e.previous.binary.charge + o.previous.binary.charge +
      (∑ j : Fin (2 ^ k), products[j.val].charge) +
      (∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge
        e.previous.binary.run.values[(gaussianFFTRoute k j).val] products[(gaussianFFTRoute k j).val].value)
    let copies := (∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.previous.binary.run.values[j.val] +
        gaussianFFTMoveCharge (k + 1) products[j.val].value)) +
      (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.previous.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].value +
        gaussianFFTMoveCharge (k + 1) values[j.val]))
    let previous : GaussianFFTControlRun (k + 1) := ⟨⟨⟨values, e.previous.binary.run.products + o.previous.binary.run.products + 2 ^ k,
        e.previous.binary.run.additions + o.previous.binary.run.additions + 2 ^ (k + 1)⟩, numeric⟩,
      e.previous.controlCharge + o.previous.controlCharge + gaussianFFTHeaderCharge D (k + 1) + copies⟩
    ⟨previous, gaussianFFTLiveMerge (gaussianVectorFootprint xs)
      (gaussianVectorFootprint ev) (gaussianVectorFootprint od)
      (gaussianVectorFootprint e.previous.binary.run.values)
      (gaussianVectorFootprint o.previous.binary.run.values)
      (gaussianVectorFootprint (products.map (fun z => z.value)))
      (gaussianVectorFootprint values) e.peak o.peak⟩

def gaussianFFTLifetimePositive (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianFFTLifetimeRun k :=
  let ys := xs.map gaussianScalarConj
  let r := gaussianFFTLifetime D k t ys
  let values := r.previous.binary.run.values.map gaussianScalarConj
  let previous : GaussianFFTControlRun k := ⟨⟨⟨values, r.previous.binary.run.products, r.previous.binary.run.additions⟩,
    r.previous.binary.charge + (∑ j : Fin (2 ^ k), (xs[j.val].2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.previous.binary.run.values[j.val].2.natAbs.size + 1))⟩,
    r.previous.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
      (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.previous.binary.run.values[j.val])⟩
  ⟨previous, max (gaussianVectorFootprint xs + r.peak)
    (gaussianVectorFootprint xs + gaussianVectorFootprint ys +
      gaussianVectorFootprint r.previous.binary.run.values + gaussianVectorFootprint values)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

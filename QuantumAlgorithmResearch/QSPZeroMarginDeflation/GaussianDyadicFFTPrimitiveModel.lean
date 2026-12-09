module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicComplexLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual live complex products in each FFT. The added peak measures the
maximum active primitive numerical-word/frame scope; vector residency is
retained separately. Parent primitive calls occur only after child FFTs return.
No old complex or FFT producer runs alongside to supply fields. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def gaussianFFTPrimitiveLive (D : ℕ) : (k : ℕ) → GaussianFFTStoredTable k →
    Vector GaussianDyadicScalar (2 ^ k) → GaussianPrimitiveLiveRun (GaussianFFTLifetimeRun k)
  | 0, _, xs =>
    ⟨⟨⟨⟨⟨xs, 0, 0⟩, 0⟩, gaussianFFTHeaderCharge D 0 +
      (∑ j : Fin (2 ^ 0), gaussianFFTMoveCharge 0 xs[j.val])⟩, gaussianVectorFootprint xs⟩, 0⟩
  | k + 1, t, xs =>
    let lower := gaussianFFTTableLower t
    let ev := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val]'(by rw [pow_succ]; have := j.isLt; omega))
    let od := Vector.ofFn (fun j : Fin (2 ^ k) => xs[2 * j.val + 1]'(by rw [pow_succ]; have := j.isLt; omega))
    let e := gaussianFFTPrimitiveLive D k lower ev
    let o := gaussianFFTPrimitiveLive D k lower od
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianComplexMulLive D (gaussianFFTTableRead t (Fin.last k) j) o.previous.previous.binary.run.values[j.val])
    let values := Vector.ofFn (fun j : Fin (2 ^ (k + 1)) =>
      let i := gaussianFFTRoute k j
      if j.val < 2 ^ k then gaussianScalarAdd e.previous.previous.binary.run.values[i.val] products[i.val].previous.value
      else gaussianScalarSub e.previous.previous.binary.run.values[i.val] products[i.val].previous.value)
    let numeric := e.previous.previous.binary.charge + o.previous.previous.binary.charge +
      (∑ j : Fin (2 ^ k), products[j.val].previous.charge) +
      (∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge
        e.previous.previous.binary.run.values[(gaussianFFTRoute k j).val] products[(gaussianFFTRoute k j).val].previous.value)
    let copies := (∑ j : Fin (2 ^ (k + 1)), gaussianFFTMoveCharge (k + 1) xs[j.val]) +
      (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge (k + 1) (gaussianFFTTableRead t (Fin.last k) j) +
        gaussianFFTMoveCharge (k + 1) o.previous.previous.binary.run.values[j.val] +
        gaussianFFTMoveCharge (k + 1) products[j.val].previous.value)) +
      (∑ j : Fin (2 ^ (k + 1)), (gaussianFFTMoveCharge (k + 1) e.previous.previous.binary.run.values[(gaussianFFTRoute k j).val] +
        gaussianFFTMoveCharge (k + 1) products[(gaussianFFTRoute k j).val].previous.value +
        gaussianFFTMoveCharge (k + 1) values[j.val]))
    let previous : GaussianFFTControlRun (k + 1) := ⟨⟨⟨values, e.previous.previous.binary.run.products + o.previous.previous.binary.run.products + 2 ^ k,
        e.previous.previous.binary.run.additions + o.previous.previous.binary.run.additions + 2 ^ (k + 1)⟩, numeric⟩,
      e.previous.previous.controlCharge + o.previous.previous.controlCharge + gaussianFFTHeaderCharge D (k + 1) + copies⟩
    let vectors : GaussianFFTLifetimeRun (k + 1) := ⟨previous, gaussianFFTLiveMerge (gaussianVectorFootprint xs)
      (gaussianVectorFootprint ev) (gaussianVectorFootprint od)
      (gaussianVectorFootprint e.previous.previous.binary.run.values)
      (gaussianVectorFootprint o.previous.previous.binary.run.values)
      (gaussianVectorFootprint (products.map (fun z => z.previous.value)))
      (gaussianVectorFootprint values) e.previous.peak o.previous.peak⟩
    ⟨vectors, max e.peak (max o.peak (Finset.univ.sup (fun j : Fin (2 ^ k) => products[j.val].peak)))⟩

def gaussianFFTPrimitiveLivePositive (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) : GaussianPrimitiveLiveRun (GaussianFFTLifetimeRun k) :=
  let ys := xs.map gaussianScalarConj
  let r := gaussianFFTPrimitiveLive D k t ys
  let values := r.previous.previous.binary.run.values.map gaussianScalarConj
  let previous : GaussianFFTControlRun k := ⟨⟨⟨values, r.previous.previous.binary.run.products, r.previous.previous.binary.run.additions⟩,
    r.previous.previous.binary.charge + (∑ j : Fin (2 ^ k), (xs[j.val].2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.previous.previous.binary.run.values[j.val].2.natAbs.size + 1))⟩,
    r.previous.previous.controlCharge + (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k xs[j.val]) +
      (∑ j : Fin (2 ^ k), gaussianFFTMoveCharge k r.previous.previous.binary.run.values[j.val])⟩
  let vectors : GaussianFFTLifetimeRun k := ⟨previous, max (gaussianVectorFootprint xs + r.previous.peak)
    (gaussianVectorFootprint xs + gaussianVectorFootprint ys +
      gaussianVectorFootprint r.previous.previous.binary.run.values + gaussianVectorFootprint values)⟩
  ⟨vectors, r.peak⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

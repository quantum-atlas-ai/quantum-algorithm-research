module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! FFTs executing binary multiplication/division with numerical scan charges.
Table creation, denominator construction, indices, array copies, allocation and
control are separate. Conjugation fees are included for the positive sign. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Two signed add/sub scans, using the actual operands of the butterfly. -/
def gaussianButterflyCharge (x y : GaussianDyadicScalar) : ℕ :=
  2 * (max x.1.natAbs.size y.1.natAbs.size + 1) +
    2 * (max x.2.natAbs.size y.2.natAbs.size + 1)

structure GaussianBinaryFFTRun (k : ℕ) where
  run : GaussianDyadicFFTRun k
  charge : ℕ

/-- Store both child transforms and each binary complex product exactly once.
Only the recursive primitive calls execute the multiplications and divisions. -/
def gaussianBinaryFFT (D : ℕ) : (k : ℕ) → GaussianTwiddleTable k →
    (Fin (2 ^ k) → GaussianDyadicScalar) → GaussianBinaryFFTRun k
  | 0, _, f => ⟨⟨Vector.ofFn f, 0, 0⟩, 0⟩
  | k + 1, t, f =>
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let e := gaussianBinaryFFT D k lower
      (fun j => f ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩)
    let o := gaussianBinaryFFT D k lower
      (fun j => f ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩)
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianBinaryComplexMul D (t (Fin.last k) j) o.run.values[j.val])
    let atIndex (j : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
      ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    ⟨⟨Vector.ofFn (fun j =>
        if j.val < 2 ^ k then gaussianScalarAdd e.run.values[(atIndex j).val] products[(atIndex j).val].value
          else gaussianScalarSub e.run.values[(atIndex j).val] products[(atIndex j).val].value),
        e.run.products + o.run.products + 2 ^ k,
        e.run.additions + o.run.additions + 2 ^ (k + 1)⟩,
      e.charge + o.charge + (∑ j : Fin (2 ^ k), products[j.val].charge) +
        (∑ j : Fin (2 ^ (k + 1)), gaussianButterflyCharge e.run.values[(atIndex j).val]
          products[(atIndex j).val].value)⟩

/-- Positive FFT, including the scans for both exact imaginary sign changes. -/
def gaussianBinaryPositiveFFT (D k : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar) : GaussianBinaryFFTRun k :=
  let r := gaussianBinaryFFT D k t (fun j => gaussianScalarConj (f j))
  ⟨⟨r.run.values.map gaussianScalarConj, r.run.products, r.run.additions⟩,
    r.charge + (∑ j : Fin (2 ^ k), ((f j).2.natAbs.size + 1)) +
      (∑ j : Fin (2 ^ k), (r.run.values[j.val].2.natAbs.size + 1))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

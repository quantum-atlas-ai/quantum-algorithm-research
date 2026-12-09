module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSquareScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A complete scanned integer exponential. Parameter generation, both actual
loops, final products/divisions and record/counter copying are paid. This is
a declared scan interpretation, not a host runtime or peak-lifetime theorem. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

structure GaussianScanExpParameters where
  squarings : ℕ
  terms : ℕ
  denominator : ℕ
  charge : ℕ

/-- Compute the old range-reduction count, Taylor cutoff and initial denominator
once, through paid additions, size scans and power-of-two writes. -/
def gaussianScanExpParameters (a B b : ℕ) : GaussianScanExpParameters :=
  let B1 := gaussianScanNatAdd B 1
  let size := gaussianScanNatSize B1.value
  let h := gaussianScanNatAdd size.value 1
  let scale := gaussianScanNatPow2 h.value
  let twice := gaussianScanNatAdd scale.value scale.value
  let b2 := gaussianScanNatAdd b 2
  let first := gaussianScanNatAdd b2.value twice.value
  let second := gaussianScanNatAdd first.value h.value
  let n := gaussianScanNatAdd second.value 3
  let ah := gaussianScanNatAdd a h.value
  let D := gaussianScanNatPow2 ah.value
  let copy := 8 * (a.size + B.size + b.size + h.value.size + n.value.size + D.value.size + 8)
  ⟨h.value, n.value, D.value,
    B1.charge + size.charge + h.charge + scale.charge + twice.charge + b2.charge +
    first.charge + second.charge + n.charge + ah.charge + D.charge + copy⟩

/-- Only the new scanned loops execute. The old counted exponential is solely
an erasure target in proofs, never an extra producer used to supply a value. -/
def gaussianScanIntegerExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianScanResult GaussianCountedExpResult :=
  let p := gaussianScanExpParameters a B b
  let r := gaussianScanExpLoop x p.denominator p.terms
  let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ p.squarings
  let scale := gaussianScanNatPow2 b
  let cast := gaussianScanNatCast scale.value
  let left := gaussianScanIntMul cast.value q.value.value.numerator.1
  let right := gaussianScanIntMul cast.value q.value.value.numerator.2
  let re := gaussianScanIntDiv left.value q.value.value.denominator
  let im := gaussianScanIntDiv right.value q.value.value.denominator
  let mulsum := gaussianScanNatAdd r.value.multiplications q.value.multiplications
  let muls := gaussianScanNatAdd mulsum.value 2
  let adds := gaussianScanNatAdd r.value.additions q.value.additions
  let copy := 8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size +
    p.terms.size + p.squarings.size + re.value.natAbs.size + im.value.natAbs.size +
    muls.value.size + adds.value.size + 8)
  ⟨⟨(re.value, im.value), p.terms, p.squarings, ⟨muls.value, adds.value, 2⟩⟩,
    p.charge + r.charge + q.charge + scale.charge + cast.charge + left.charge + right.charge +
    re.charge + im.charge + mulsum.charge + muls.charge + adds.charge + copy⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

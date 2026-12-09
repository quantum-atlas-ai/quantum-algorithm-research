module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Complete scalar exp interpretation through the declared scan API.
Setup, both loops, final binary products/divisions and record copying are
charged. Fee instrumentation itself, host runtime and peak storage are not. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianExpScanSetup where
  terms : ℕ
  squarings : ℕ
  denominator : ℕ

/-- Compute the original cutoff and working denominator through paid calls.
The value of B is never confused with the length of its binary encoding. -/
def gaussianScanExpSetup (a B b : ℕ) : GaussianScanResult GaussianExpScanSetup :=
  let B1 := gaussianScanNatAdd B 1
  let bits := gaussianScanNatSize B1.value
  let h := gaussianScanNatAdd bits.value 1
  let power := gaussianScanNatPow2 h.value
  let twice := gaussianScanNatAdd power.value power.value
  let precision := gaussianScanNatAdd b 2
  let n0 := gaussianScanNatAdd precision.value twice.value
  let n1 := gaussianScanNatAdd n0.value h.value
  let n := gaussianScanNatAdd n1.value 3
  let ah := gaussianScanNatAdd a h.value
  let denominator := gaussianScanNatPow2 ah.value
  let copy := 8 * (a.size + B.size + b.size + n.value.size + h.value.size + denominator.value.size + 8)
  ⟨⟨n.value, h.value, denominator.value⟩,
    B1.charge + bits.charge + h.charge + power.charge + twice.charge + precision.charge +
      n0.charge + n1.charge + n.charge + ah.charge + denominator.charge + copy⟩

/-- Binary multiplication and division supply the two actual output words.
The original production counters are updated and copied as part of the run. -/
def gaussianScanExpFinish (b n h : ℕ) (r : GaussianExpIntegerState)
    (q : GaussianIntegerSquareResult) : GaussianScanResult GaussianCountedExpResult :=
  let scale := gaussianScanNatPow2 b
  let cast := gaussianScanNatCast scale.value
  let re := gaussianScanIntMul cast.value q.value.numerator.1
  let im := gaussianScanIntMul cast.value q.value.numerator.2
  let qr := gaussianScanIntDiv re.value q.value.denominator
  let qi := gaussianScanIntDiv im.value q.value.denominator
  let m0 := gaussianScanNatAdd r.multiplications q.multiplications
  let muls := gaussianScanNatAdd m0.value 2
  let adds := gaussianScanNatAdd r.additions q.additions
  let copy := 8 * (b.size + n.size + h.size + q.value.numerator.1.natAbs.size +
    q.value.numerator.2.natAbs.size + q.value.denominator.size + r.multiplications.size +
    r.additions.size + q.multiplications.size + q.additions.size +
    qr.value.natAbs.size + qi.value.natAbs.size + muls.value.size + adds.value.size + 16)
  ⟨⟨(qr.value, qi.value), n, h, ⟨muls.value, adds.value, 2⟩⟩,
    scale.charge + cast.charge + re.charge + im.charge + qr.charge + qi.charge +
      m0.charge + muls.charge + adds.charge + copy⟩

/-- One setup, one Taylor loop, one restoration loop and one paid finish.
Every returned value is supplied by these executions, never by a side run. -/
def gaussianScanIntegerExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianScanResult GaussianCountedExpResult :=
  let setup := gaussianScanExpSetup a B b
  let r := gaussianScanExpLoop x setup.value.denominator setup.value.terms
  let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ setup.value.squarings
  let finish := gaussianScanExpFinish b setup.value.terms setup.value.squarings r.value q.value
  ⟨finish.value, setup.charge + r.charge + q.charge + finish.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

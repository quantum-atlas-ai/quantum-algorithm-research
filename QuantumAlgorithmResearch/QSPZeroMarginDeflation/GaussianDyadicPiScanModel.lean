module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual fraction-free Machin pi through the same binary/scan primitives.
The two arctan loops and final combination retain all production counters.
Fee instrumentation, host runtime and peak storage are not certified. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gaussianAtanStateScan (r : GaussianAtanIntegerState) : ℕ :=
  r.weight.size + r.denominator.size + r.numerator.natAbs.size + r.sign.natAbs.size +
    r.multiplications.size + r.additions.size

/-- Seven genuine products; indices, signs, counters and copies are also paid. -/
def gaussianScanAtanStep (D n : ℕ) (r : GaussianAtanIntegerState) :
    GaussianScanResult GaussianAtanIntegerState :=
  let twice := gaussianScanNatAdd n n
  let odd := gaussianScanNatAdd twice.value 1
  let square := gaussianScanNatMul D D
  let scale := gaussianScanNatMul square.value odd.value
  let term := gaussianScanNatMul D r.weight
  let weight := gaussianScanNatMul odd.value r.weight
  let denominator := gaussianScanNatMul scale.value r.denominator
  let sc := gaussianScanNatCast scale.value
  let tc := gaussianScanNatCast term.value
  let scaled := gaussianScanIntMul sc.value r.numerator
  let signed := gaussianScanIntMul r.sign tc.value
  let numerator := gaussianScanIntAdd scaled.value signed.value
  let sign := gaussianScanIntNeg r.sign
  let muls := gaussianScanNatAdd r.multiplications 7
  let adds := gaussianScanNatAdd r.additions 1
  let out : GaussianAtanIntegerState :=
    ⟨weight.value, denominator.value, numerator.value, sign.value, muls.value, adds.value⟩
  ⟨out, twice.charge + odd.charge + square.charge + scale.charge + term.charge + weight.charge +
    denominator.charge + sc.charge + tc.charge + scaled.charge + signed.charge + numerator.charge +
    sign.charge + muls.charge + adds.charge +
    8 * (D.size + n.size + odd.value.size + gaussianAtanStateScan r + gaussianAtanStateScan out + 8)⟩

/-- Each step consumes the previous paid result once, including its counters. -/
def gaussianScanAtanLoop (D : ℕ) : ℕ → GaussianScanResult GaussianAtanIntegerState
  | 0 => ⟨⟨1, 1, 0, 1, 0, 0⟩, D.size + 8⟩
  | n + 1 =>
    let r := gaussianScanAtanLoop D n
    let s := gaussianScanAtanStep D n r.value
    ⟨s.value, r.charge + s.charge⟩

/-- The final value and old arithmetic counts come from the two paid loops. -/
def gaussianScanPiFinish (k : ℕ) (a c : GaussianAtanIntegerState) : GaussianScanResult GaussianCountedPi :=
  let ad := gaussianScanNatCast a.denominator
  let cd := gaussianScanNatCast c.denominator
  let an := gaussianScanIntMul 16 a.numerator
  let ac := gaussianScanIntMul an.value cd.value
  let cn := gaussianScanIntMul 4 c.numerator
  let ca := gaussianScanIntMul cn.value ad.value
  let numerator := gaussianScanIntSub ac.value ca.value
  let denominator := gaussianScanNatMul a.denominator c.denominator
  let m0 := gaussianScanNatAdd a.multiplications c.multiplications
  let muls := gaussianScanNatAdd m0.value 5
  let a0 := gaussianScanNatAdd a.additions c.additions
  let adds := gaussianScanNatAdd a0.value 1
  let copy := 8 * (k.size + a.numerator.natAbs.size + a.denominator.size +
    c.numerator.natAbs.size + c.denominator.size + a.multiplications.size + c.multiplications.size +
    a.additions.size + c.additions.size + numerator.value.natAbs.size + denominator.value.size +
    muls.value.size + adds.value.size + 16)
  ⟨⟨⟨numerator.value, denominator.value⟩, ⟨muls.value, adds.value, 0⟩⟩,
    ad.charge + cd.charge + an.charge + ac.charge + cn.charge + ca.charge + numerator.charge +
    denominator.charge + m0.charge + muls.charge + a0.charge + adds.charge + copy⟩

/-- One paid cutoff and two actual reciprocal-arctan runs, followed by one
paid Machin combination. There is no parallel reference pi computation. -/
def gaussianScanPi (k : ℕ) : GaussianScanResult GaussianCountedPi :=
  let n := gaussianScanNatAdd k 3
  let a := gaussianScanAtanLoop 5 n.value
  let c := gaussianScanAtanLoop 239 n.value
  let out := gaussianScanPiFinish k a.value c.value
  ⟨out.value, n.charge + a.charge + c.charge + out.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

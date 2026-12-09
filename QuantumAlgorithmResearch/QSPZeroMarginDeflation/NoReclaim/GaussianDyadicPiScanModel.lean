module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual fraction-free Machin loops through the shared scan primitives.
Fees include index generation, signs, casts, counters, record reads/writes
and loop control. They describe these scans, not host runtime or allocation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- Eight scans cover scheduling, control and all six old record fields. -/
def gaussianScanAtanStepCopy (D n : ℕ) (r out : GaussianAtanIntegerState) : ℕ :=
  8 * (D.size + n.size +
    r.weight.size + r.denominator.size + r.numerator.natAbs.size + r.sign.natAbs.size +
    r.multiplications.size + r.additions.size +
    out.weight.size + out.denominator.size + out.numerator.natAbs.size + out.sign.natAbs.size +
    out.multiplications.size + out.additions.size + 8)

/-- The seven numerical products are executed once each. The extra product
constructs the actual odd index; the old counters retain their old meaning. -/
def gaussianScanAtanLoop (D : ℕ) : ℕ → GaussianScanResult GaussianAtanIntegerState
  | 0 => ⟨⟨1, 1, 0, 1, 0, 0⟩, 8 * (D.size + 8)⟩
  | n + 1 =>
    let r := gaussianScanAtanLoop D n
    let twice := gaussianScanNatMul 2 n
    let odd := gaussianScanNatAdd twice.value 1
    let square := gaussianScanNatMul D D
    let scale := gaussianScanNatMul square.value odd.value
    let term := gaussianScanNatMul D r.value.weight
    let weight := gaussianScanNatMul odd.value r.value.weight
    let denominator := gaussianScanNatMul scale.value r.value.denominator
    let scaleCast := gaussianScanNatCast scale.value
    let termCast := gaussianScanNatCast term.value
    let scaled := gaussianScanIntMul scaleCast.value r.value.numerator
    let signed := gaussianScanIntMul r.value.sign termCast.value
    let numerator := gaussianScanIntAdd scaled.value signed.value
    let sign := gaussianScanIntNeg r.value.sign
    let muls := gaussianScanNatAdd r.value.multiplications 7
    let adds := gaussianScanNatAdd r.value.additions 1
    let out : GaussianAtanIntegerState :=
      ⟨weight.value, denominator.value, numerator.value, sign.value, muls.value, adds.value⟩
    ⟨out, r.charge + twice.charge + odd.charge + square.charge + scale.charge + term.charge +
      weight.charge + denominator.charge + scaleCast.charge + termCast.charge +
      scaled.charge + signed.charge + numerator.charge + sign.charge + muls.charge + adds.charge +
      gaussianScanAtanStepCopy D n r.value out⟩

/-- Fixed old cutoff k+3 at both denominators, followed by all four signed
products, subtraction and the denominator product. No reference run executes. -/
def gaussianScanIntegerPi (k : ℕ) : GaussianScanResult GaussianLogFraction :=
  let cutoff := gaussianScanNatAdd k 3
  let a := gaussianScanAtanLoop 5 cutoff.value
  let c := gaussianScanAtanLoop 239 cutoff.value
  let ad := gaussianScanNatCast a.value.denominator
  let cd := gaussianScanNatCast c.value.denominator
  let a16 := gaussianScanIntMul 16 a.value.numerator
  let left := gaussianScanIntMul a16.value cd.value
  let c4 := gaussianScanIntMul 4 c.value.numerator
  let right := gaussianScanIntMul c4.value ad.value
  let numerator := gaussianScanIntSub left.value right.value
  let denominator := gaussianScanNatMul a.value.denominator c.value.denominator
  let copy := 8 * (k.size + cutoff.value.size +
    a.value.weight.size + a.value.denominator.size + a.value.numerator.natAbs.size + a.value.sign.natAbs.size +
    a.value.multiplications.size + a.value.additions.size +
    c.value.weight.size + c.value.denominator.size + c.value.numerator.natAbs.size + c.value.sign.natAbs.size +
    c.value.multiplications.size + c.value.additions.size +
    numerator.value.natAbs.size + denominator.value.size + 16)
  ⟨⟨numerator.value, denominator.value⟩,
    cutoff.charge + a.charge + c.charge + ad.charge + cd.charge + a16.charge + left.charge +
    c4.charge + right.charge + numerator.charge + denominator.charge + copy⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

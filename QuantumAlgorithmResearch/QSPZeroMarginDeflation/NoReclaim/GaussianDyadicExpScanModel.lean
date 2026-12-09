module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Fraction-free complex Taylor execution through the shared scanned binary
primitives. Fees include input/header scans, loop control, counters, casts and
record reads/writes; they do not describe host runtime or peak storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- Eight passes cover control, signed field access and record copying. -/
def gaussianScanExpStepCopy (x : GaussianDyadicScalar) (D j : ℕ)
    (r out : GaussianExpIntegerState) : ℕ :=
  8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + j.size +
    r.power.1.natAbs.size + r.power.2.natAbs.size +
    r.numerator.1.natAbs.size + r.numerator.2.natAbs.size +
    r.denominator.size + r.multiplications.size + r.additions.size +
    out.power.1.natAbs.size + out.power.2.natAbs.size +
    out.numerator.1.natAbs.size + out.numerator.2.natAbs.size +
    out.denominator.size + out.multiplications.size + out.additions.size + 16)

/-- Eight actual binary products, four numerical signed additions/subtractions,
and separately paid index/counter additions and the natural-to-signed cast.
Only scanned results feed the next state; the reference recurrence is absent. -/
def gaussianScanExpLoop (x : GaussianDyadicScalar) (D : ℕ) :
    ℕ → GaussianScanResult GaussianExpIntegerState
  | 0 => ⟨⟨(1, 0), (0, 0), 1, 0, 0⟩,
      8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + 16)⟩
  | n + 1 =>
    let r := gaussianScanExpLoop x D n
    let index := gaussianScanNatAdd n 1
    let ac := gaussianScanIntMul r.value.power.1 x.1
    let bd := gaussianScanIntMul r.value.power.2 x.2
    let ad := gaussianScanIntMul r.value.power.1 x.2
    let bc := gaussianScanIntMul r.value.power.2 x.1
    let re := gaussianScanIntSub ac.value bd.value
    let im := gaussianScanIntAdd ad.value bc.value
    let sr := gaussianScanIntAdd r.value.numerator.1 r.value.power.1
    let si := gaussianScanIntAdd r.value.numerator.2 r.value.power.2
    let scale := gaussianScanNatMul index.value D
    let cast := gaussianScanNatCast scale.value
    let nr := gaussianScanIntMul cast.value sr.value
    let ni := gaussianScanIntMul cast.value si.value
    let denominator := gaussianScanNatMul scale.value r.value.denominator
    let muls := gaussianScanNatAdd r.value.multiplications 8
    let adds := gaussianScanNatAdd r.value.additions 4
    let out : GaussianExpIntegerState :=
      ⟨(re.value, im.value), (nr.value, ni.value), denominator.value, muls.value, adds.value⟩
    ⟨out, r.charge + index.charge + ac.charge + bd.charge + ad.charge + bc.charge +
      re.charge + im.charge + sr.charge + si.charge + scale.charge + cast.charge +
      nr.charge + ni.charge + denominator.charge + muls.charge + adds.charge +
      gaussianScanExpStepCopy x D index.value r.value out⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual scan interpretation of the two integer exponential loops.
The charge covers these loops, their counters and record copies only.
Parameter selection, final scaling/division, pi and split assembly are separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Four executed binary products, then the two signed sums. -/
def gaussianScanComplexMul (x y : GaussianDyadicScalar) : GaussianScanResult GaussianDyadicScalar :=
  let rr := gaussianScanIntMul x.1 y.1
  let ii := gaussianScanIntMul x.2 y.2
  let ri := gaussianScanIntMul x.1 y.2
  let ir := gaussianScanIntMul x.2 y.1
  let re := gaussianScanIntSub rr.value ii.value
  let im := gaussianScanIntAdd ri.value ir.value
  ⟨(re.value, im.value), rr.charge + ii.charge + ri.charge + ir.charge + re.charge + im.charge⟩

/-- All seven fields of an old Taylor record are scanned and copied. -/
def gaussianExpStateScan (r : GaussianExpIntegerState) : ℕ :=
  r.power.1.natAbs.size + r.power.2.natAbs.size +
    r.numerator.1.natAbs.size + r.numerator.2.natAbs.size +
    r.denominator.size + r.multiplications.size + r.additions.size

/-- The paid recurrence returns the actual binary results, not an old side run. -/
def gaussianScanExpLoop (x : GaussianDyadicScalar) (D : ℕ) :
    ℕ → GaussianScanResult GaussianExpIntegerState
  | 0 => ⟨⟨(1, 0), (0, 0), 1, 0, 0⟩, x.1.natAbs.size + x.2.natAbs.size + D.size + 8⟩
  | n + 1 =>
    let r := gaussianScanExpLoop x D n
    let j := gaussianScanNatAdd n 1
    let scale := gaussianScanNatMul j.value D
    let cast := gaussianScanNatCast scale.value
    let power := gaussianScanComplexMul r.value.power x
    let re := gaussianScanIntAdd r.value.numerator.1 r.value.power.1
    let im := gaussianScanIntAdd r.value.numerator.2 r.value.power.2
    let nr := gaussianScanIntMul cast.value re.value
    let ni := gaussianScanIntMul cast.value im.value
    let den := gaussianScanNatMul scale.value r.value.denominator
    let muls := gaussianScanNatAdd r.value.multiplications 8
    let adds := gaussianScanNatAdd r.value.additions 4
    let out : GaussianExpIntegerState :=
      ⟨power.value, (nr.value, ni.value), den.value, muls.value, adds.value⟩
    ⟨out, r.charge + j.charge + scale.charge + cast.charge + power.charge + re.charge +
      im.charge + nr.charge + ni.charge + den.charge + muls.charge + adds.charge +
      8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + j.value.size +
        gaussianExpStateScan r.value + gaussianExpStateScan out + 8)⟩

/-- Read/copy both fraction components, denominator and production counters. -/
def gaussianSquareStateScan (r : GaussianIntegerSquareResult) : ℕ :=
  r.value.numerator.1.natAbs.size + r.value.numerator.2.natAbs.size +
    r.value.denominator.size + r.multiplications.size + r.additions.size

/-- Exact range-restoration squaring with paid binary multiplication. -/
def gaussianScanSquareLoop (x : GaussianIntegerFraction) :
    ℕ → GaussianScanResult GaussianIntegerSquareResult
  | 0 => ⟨⟨x, 0, 0⟩, x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 8⟩
  | h + 1 =>
    let r := gaussianScanSquareLoop x h
    let index := gaussianScanNatAdd h 1
    let num := gaussianScanComplexMul r.value.value.numerator r.value.value.numerator
    let den := gaussianScanNatMul r.value.value.denominator r.value.value.denominator
    let muls := gaussianScanNatAdd r.value.multiplications 5
    let adds := gaussianScanNatAdd r.value.additions 2
    let out : GaussianIntegerSquareResult := ⟨⟨num.value, den.value⟩, muls.value, adds.value⟩
    ⟨out, r.charge + index.charge + num.charge + den.charge + muls.charge + adds.charge +
      8 * (index.value.size + gaussianSquareStateScan r.value + gaussianSquareStateScan out + 8)⟩

/-- Same counted exponential, using the paid loop outputs in final divisions.
Only the two loop fees are claimed here: the selector, scale and tail remain uncharged. -/
def gaussianLoopScanIntegerExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    GaussianScanResult GaussianCountedExpResult :=
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  let r := gaussianScanExpLoop x (2 ^ (a + h)) n
  let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ h
  let D : ℤ := q.value.value.denominator
  let scale := (2 : ℤ) ^ b
  ⟨⟨((scale * q.value.value.numerator.1) / D, (scale * q.value.value.numerator.2) / D), n, h,
      ⟨r.value.multiplications + q.value.multiplications + 2,
        r.value.additions + q.value.additions, 2⟩⟩, r.charge + q.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

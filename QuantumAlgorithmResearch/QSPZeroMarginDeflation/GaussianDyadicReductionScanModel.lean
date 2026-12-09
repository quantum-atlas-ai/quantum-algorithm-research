module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Paid signed-divisor divmod and the actual reduced-angle scalar.
One binary divmod returns both fields, including negative/zero divisors.
Fees use the existing scan interpretation, not host runtime or storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Copy divisor magnitude and inspect its sign; negate only the quotient.
Euclidean remainder is unchanged when the divisor's sign changes. -/
def gaussianScanIntDivMod (x y : ℤ) : GaussianScanResult (ℤ × ℤ) :=
  let r := gaussianChargedSignedDivision x y.natAbs
  let q := if y < 0 then gaussianScanIntNeg r.value.quotient
    else (⟨r.value.quotient, r.value.quotient.natAbs.size + 1⟩ : GaussianScanResult ℤ)
  ⟨(q.value, r.value.remainder), r.charge + q.charge + 2 * (y.natAbs.size + 1) +
    8 * (x.natAbs.size + y.natAbs.size + q.value.natAbs.size + r.value.remainder.natAbs.size + 4)⟩

/-- All products, power writing, divmod and final record copying are paid. -/
def gaussianScanPhaseReduction (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    GaussianScanResult GaussianPhaseReduction :=
  let index := gaussianScanNatAdd a 1
  let low := gaussianScanNatPow2 a
  let high := gaussianScanNatPow2 index.value
  let hc := gaussianScanNatCast high.value
  let dc := gaussianScanNatCast pi.denominator
  let numerator := gaussianScanIntMul y dc.value
  let modulus := gaussianScanIntMul hc.value pi.numerator
  let division := gaussianScanIntDivMod numerator.value modulus.value
  let denominator := gaussianScanNatMul low.value pi.denominator
  let out : GaussianPhaseReduction := ⟨division.value.1, division.value.2, denominator.value⟩
  ⟨out, index.charge + low.charge + high.charge + hc.charge + dc.charge + numerator.charge +
    modulus.charge + division.charge + denominator.charge +
    8 * (a.size + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size +
      out.quotient.natAbs.size + out.remainder.natAbs.size + out.denominator.size + 8)⟩

/-- One paid pi, one paid reduction and one final paid scale/division.
The returned angle is computed by these calls, not a reference producer. -/
def gaussianScanReducedAngle (a : ℕ) (y : ℤ) (b : ℕ) : GaussianScanResult ℤ :=
  let m := gaussianScanNatSize y.natAbs
  let bm := gaussianScanNatAdd b m.value
  let K := gaussianScanNatAdd bm.value 2
  let pi := gaussianScanPi K.value
  let reduction := gaussianScanPhaseReduction a y pi.value.value
  let p := gaussianScanNatAdd b 3
  let scale := gaussianScanNatPow2 p.value
  let sc := gaussianScanNatCast scale.value
  let numerator := gaussianScanIntMul sc.value reduction.value.remainder
  let angle := gaussianScanIntDiv numerator.value reduction.value.denominator
  ⟨angle.value, m.charge + bm.charge + K.charge + pi.charge + reduction.charge + p.charge +
    scale.charge + sc.charge + numerator.charge + angle.charge +
    8 * (a.size + b.size + y.natAbs.size + angle.value.natAbs.size + 8)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScanModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual signed phase reduction and angle production with declared scan fees.
The signed divmod executes one binary division, including at zero modulus.
The angle program shares one actual scanned Machin fraction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- Euclidean remainder is unchanged by a divisor sign; only the quotient
is negated. The four scans pay magnitude conversion, sign inspection and
input/output copies, including the zero-divisor path. -/
def gaussianScanSignedDivMod (x modulus : ℤ) : GaussianScanResult (ℤ × ℤ) :=
  let r := gaussianChargedSignedDivision x modulus.natAbs
  let q := if modulus < 0 then gaussianScanIntNeg r.value.quotient
    else ⟨r.value.quotient, r.value.quotient.natAbs.size + 1⟩
  ⟨(q.value, r.value.remainder), r.charge + q.charge +
    4 * (x.natAbs.size + modulus.natAbs.size + q.value.natAbs.size +
      r.value.remainder.natAbs.size + 8)⟩

/-- Every operand product and both powers are produced by shared scans.
One signed divmod supplies both quotient and remainder. -/
def gaussianScanPhaseReduction (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    GaussianScanResult GaussianPhaseReduction :=
  let exponent := gaussianScanNatAdd a 1
  let power := gaussianScanNatPow2 a
  let nextPower := gaussianScanNatPow2 exponent.value
  let denominatorCast := gaussianScanNatCast pi.denominator
  let powerCast := gaussianScanNatCast nextPower.value
  let numerator := gaussianScanIntMul y denominatorCast.value
  let modulus := gaussianScanIntMul powerCast.value pi.numerator
  let division := gaussianScanSignedDivMod numerator.value modulus.value
  let denominator := gaussianScanNatMul power.value pi.denominator
  let out : GaussianPhaseReduction := ⟨division.value.1, division.value.2, denominator.value⟩
  let copy := 8 * (a.size + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size +
    exponent.value.size + power.value.size + nextPower.value.size + numerator.value.natAbs.size +
    modulus.value.natAbs.size + out.quotient.natAbs.size + out.remainder.natAbs.size +
    out.denominator.size + 8)
  ⟨out, exponent.charge + power.charge + nextPower.charge + denominatorCast.charge +
    powerCast.charge + numerator.charge + modulus.charge + division.charge + denominator.charge + copy⟩

/-- Size and precision selection are paid; the actual pi result feeds the
actual reduction and its remainder feeds the final binary division. -/
def gaussianScanReducedAngle (a : ℕ) (y : ℤ) (b : ℕ) : GaussianScanResult ℤ :=
  let size := gaussianScanNatSize y.natAbs
  let base := gaussianScanNatAdd b size.value
  let precision := gaussianScanNatAdd base.value 2
  let pi := gaussianScanIntegerPi precision.value
  let reduction := gaussianScanPhaseReduction a y pi.value
  let p := gaussianScanNatAdd b 3
  let power := gaussianScanNatPow2 p.value
  let powerCast := gaussianScanNatCast power.value
  let scaled := gaussianScanIntMul powerCast.value reduction.value.remainder
  let angle := gaussianScanIntDiv scaled.value reduction.value.denominator
  let copy := 8 * (a.size + y.natAbs.size + b.size + size.value.size + base.value.size +
    precision.value.size + pi.value.numerator.natAbs.size + pi.value.denominator.size +
    reduction.value.quotient.natAbs.size + reduction.value.remainder.natAbs.size +
    reduction.value.denominator.size + p.value.size + power.value.size +
    scaled.value.natAbs.size + angle.value.natAbs.size + 16)
  ⟨angle.value, size.charge + base.charge + precision.charge + pi.charge + reduction.charge +
    p.charge + power.charge + powerCast.charge + scaled.charge + angle.charge + copy⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

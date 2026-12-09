import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRootData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterData
set_option backward.isDefEq.respectTransparency false
/-!
# Actual signed r quotient using an executed integer upper root

The declared scan fee covers this scalar r core, including all operand
formation, powers, copies and the root run. The angle/cos producer's fee,
fee instrumentation, host timing and reversible compilation are separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

/-- The root numerator and divisor are formed from the same actual binary square. -/
def q1DyadicRScan (z : ℤ) (b k d : ℕ) : GaussianScanResult ℤ :=
  let exponent := gaussianScanNatAdd b b
  let Q := gaussianScanNatPow2 exponent.value
  let D := gaussianScanNatMul 4 Q.value
  let square := gaussianScanIntMul z z
  let squareNat := gaussianScanIntToNat square.value
  let A := gaussianScanNatSub D.value squareNat.value
  let root := q1RootScan A.value D.value k
  let upperNumerator := gaussianScanNatAdd root.lower 1
  let powerB := gaussianScanNatPow2 b
  let powerK := gaussianScanNatPow2 k
  let powerD := gaussianScanNatPow2 d
  let castK := gaussianScanNatCast powerK.value
  let castD := gaussianScanNatCast powerD.value
  let signed3 := gaussianScanIntMul 3 z
  let numerator := gaussianScanIntMul signed3.value castK.value
  let dividend := gaussianScanIntMul castD.value numerator.value
  let twiceB := gaussianScanNatAdd powerB.value powerB.value
  let denominator := gaussianScanNatMul twiceB.value upperNumerator.value
  let division := gaussianScanIntDiv dividend.value denominator.value
  ⟨division.value,
    exponent.charge+Q.charge+D.charge+square.charge+squareNat.charge+A.charge+
    root.charge+upperNumerator.charge+powerB.charge+powerK.charge+powerD.charge+
    castK.charge+castD.charge+signed3.charge+numerator.charge+dividend.charge+
    twiceB.charge+denominator.charge+division.charge⟩

def q1DyadicRNumerator (z : ℤ) (b k d : ℕ) : ℤ := (q1DyadicRScan z b k d).value

def q1AngleRNumerator (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) : ℤ :=
  q1DyadicRNumerator (q1AngleCosineNumerator N j a p b) b k d

end QuantumAlgorithmResearch.RitzQuantumAccess

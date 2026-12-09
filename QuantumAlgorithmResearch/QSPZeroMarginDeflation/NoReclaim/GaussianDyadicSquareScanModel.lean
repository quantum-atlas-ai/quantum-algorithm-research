module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact shared-denominator square restoration through binary products.
The explicit scan fees cover record reads/writes and recursive control;
they describe the declared scan interpretation, not host execution time. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- Copy all input fields and initialize both counters, even at zero steps. -/
def gaussianScanSquareInputCharge (x : GaussianIntegerFraction) : ℕ :=
  8 * (x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 16)

/-- Read/write both records and the current/next recursive indices.
Signed products already pay their sign scans; the natural product pays casts. -/
def gaussianScanSquareMoveCharge (i : ℕ) (r s : GaussianIntegerSquareResult) : ℕ :=
  8 * (i.size + (i + 1).size +
    r.value.numerator.1.natAbs.size + r.value.numerator.2.natAbs.size + r.value.denominator.size +
    s.value.numerator.1.natAbs.size + s.value.numerator.2.natAbs.size + s.value.denominator.size +
    r.multiplications.size + r.additions.size + s.multiplications.size + s.additions.size + 16)

/-- Four signed binary products, one natural binary product and two signed
add/sub scans. Both old operation counters are updated by paid scans. -/
def gaussianScanSquareStep (i : ℕ) (r : GaussianIntegerSquareResult) :
    GaussianScanResult GaussianIntegerSquareResult :=
  let aa := gaussianScanIntMul r.value.numerator.1 r.value.numerator.1
  let bb := gaussianScanIntMul r.value.numerator.2 r.value.numerator.2
  let ab := gaussianScanIntMul r.value.numerator.1 r.value.numerator.2
  let ba := gaussianScanIntMul r.value.numerator.2 r.value.numerator.1
  let re := gaussianScanIntSub aa.value bb.value
  let im := gaussianScanIntAdd ab.value ba.value
  let den := gaussianScanNatMul r.value.denominator r.value.denominator
  let muls := gaussianScanNatAdd r.multiplications 5
  let adds := gaussianScanNatAdd r.additions 2
  let s : GaussianIntegerSquareResult := ⟨⟨(re.value, im.value), den.value⟩, muls.value, adds.value⟩
  ⟨s, aa.charge + bb.charge + ab.charge + ba.charge + re.charge + im.charge +
    den.charge + muls.charge + adds.charge + gaussianScanSquareMoveCharge i r s⟩

/-- The producer executes only scanned arithmetic; the reference recurrence
is used exclusively in proofs. Recursion and every input field are paid. -/
def gaussianScanSquareLoop (x : GaussianIntegerFraction) : ℕ →
    GaussianScanResult GaussianIntegerSquareResult
  | 0 => ⟨⟨x, 0, 0⟩, gaussianScanSquareInputCharge x⟩
  | i + 1 =>
    let r := gaussianScanSquareLoop x i
    let s := gaussianScanSquareStep i r.value
    ⟨s.value, r.charge + s.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

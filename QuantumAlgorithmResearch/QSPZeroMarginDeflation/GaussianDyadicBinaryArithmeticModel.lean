module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionCostModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Standard binary shift/add multiplication in the declared scan semantics.
The counted value is computed by radix steps, never by a hidden product call.
The fees do not measure the host runtime or the cost of instrumentation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianNaturalMulRun where
  value : ℕ
  rounds : ℕ
  charge : ℕ
  deriving Repr, DecidableEq

/-- Scan fees for input-bit extraction, doubling, the taken add and counter.
A scan of an L-bit field costs L+1, as in the division model. -/
def gaussianMulStepCharge (y tailInput : ℕ) (bit : Bool) (r : GaussianNaturalMulRun) : ℕ :=
  4 * (tailInput.size + 1) + 2 * (r.value.size + 1) +
    (if bit then max (r.value + r.value).size y.size + 1 else 0) +
    (r.rounds.size + 1) + 4

/-- Shift/add reads one multiplier bit and shares the previously computed value. -/
def gaussianNaturalMul (x y : ℕ) : GaussianNaturalMulRun :=
  Nat.binaryRec (motive := fun _ => GaussianNaturalMulRun) ⟨0, 0, y.size + 1⟩
    (fun bit tailInput r =>
      ⟨r.value + r.value + (if bit then y else 0), r.rounds + 1,
        r.charge + gaussianMulStepCharge y tailInput bit r⟩) x

structure GaussianBinaryMulRun where
  value : ℤ
  rounds : ℕ
  charge : ℕ
  deriving Repr, DecidableEq

/-- Six whole-input scans allow for signs and conversion; no signed product
is evaluated to determine its sign. The magnitude kernel is shared once. -/
def gaussianSignedMul (x y : ℤ) : GaussianBinaryMulRun :=
  let r := gaussianNaturalMul x.natAbs y.natAbs
  let value : ℤ := if x < 0 then (if y < 0 then r.value else -(r.value : ℤ))
    else (if y < 0 then -(r.value : ℤ) else r.value)
  ⟨value, r.rounds, r.charge + 6 * (x.natAbs.size + y.natAbs.size + 2)⟩

structure GaussianBinaryScalarRun where
  value : GaussianDyadicScalar
  charge : ℕ
  deriving Repr, DecidableEq

/-- Four actual binary products, two numerator additions and two shared
binary divmods. Fee fields cover only these numerical operations. -/
def gaussianBinaryComplexMul (D : ℕ) (x y : GaussianDyadicScalar) : GaussianBinaryScalarRun :=
  let ac := gaussianSignedMul x.1 y.1
  let bd := gaussianSignedMul x.2 y.2
  let ad := gaussianSignedMul x.1 y.2
  let bc := gaussianSignedMul x.2 y.1
  let re := gaussianChargedSignedDivision (ac.value - bd.value) D
  let im := gaussianChargedSignedDivision (ad.value + bc.value) D
  let adds := 2 * (max ac.value.natAbs.size bd.value.natAbs.size + 1) +
    2 * (max ad.value.natAbs.size bc.value.natAbs.size + 1)
  ⟨(re.value.quotient, im.value.quotient),
    ac.charge + bd.charge + ad.charge + bc.charge + adds + re.charge + im.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

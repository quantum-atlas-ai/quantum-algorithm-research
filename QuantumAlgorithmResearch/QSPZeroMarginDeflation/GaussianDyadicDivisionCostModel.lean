module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A declared scan-cost semantics for the binary division kernel.
A scan of an L-bit operand costs L+1 units. Fees cover input inspection/shift,
quotient/remainder bit append, comparison, the taken subtraction and radix
counter update. This does not certify the host Nat implementation, cost-counter
instrumentation, allocation/GC, or a complete bit-machine implementation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Local fees follow the actual branch and the widths of its actual operands.
No quadratic total budget is inserted into the program as an assumed cost. -/
def gaussianDivisionStepCharge (D tailInput : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) : ℕ :=
  let trial := Nat.bit bit r.remainder
  let width := max D.size trial.size + 1
  4 * (tailInput.size + 1) + 2 * (r.quotient.size + 1) + 2 * (r.remainder.size + 1) +
    2 * width + (if D ≤ trial then width else 0) + (r.rounds.size + 1) + 4

structure GaussianNaturalDivisionCharged where
  value : GaussianNaturalDivisionRun
  charge : ℕ
  deriving Repr, DecidableEq

/-- Cost interpretation of the same radix recursion, sharing its actual state. -/
def gaussianChargedNaturalDivision (D n : ℕ) : GaussianNaturalDivisionCharged :=
  Nat.binaryRec (motive := fun _ => GaussianNaturalDivisionCharged) ⟨⟨0, 0, 0⟩, D.size + 1⟩
    (fun bit tailInput r => ⟨gaussianDivisionStep D bit r.value,
      r.charge + gaussianDivisionStepCharge D tailInput bit r.value⟩) n

structure GaussianSignedDivisionCharged where
  value : GaussianSignedDivisionRun
  charge : ℕ
  deriving Repr, DecidableEq

/-- Six full-width scan allowances cover the signed input/correction wrapper.
The zero-divisor path returns immediately, as in the uncharged total function. -/
def gaussianChargedSignedDivision (n : ℤ) (D : ℕ) : GaussianSignedDivisionCharged :=
  if D = 0 then ⟨⟨0, n, 0⟩, n.natAbs.size + 1⟩ else
  let r := gaussianChargedNaturalDivision D n.natAbs
  let value : GaussianSignedDivisionRun :=
    if 0 ≤ n then ⟨r.value.quotient, r.value.remainder, r.value.rounds⟩ else
    if r.value.remainder = 0 then ⟨-(r.value.quotient : ℤ), 0, r.value.rounds⟩ else
      ⟨-(r.value.quotient : ℤ) - 1, (D : ℤ) - r.value.remainder, r.value.rounds⟩
  ⟨value, r.charge + 6 * (n.natAbs.size + D.size + 2)⟩

/-- Actual exp output plus charges for its final two binary divisions only.
Fraction construction and all preceding exp arithmetic are outside this field. -/
structure GaussianBinaryExpCharged where
  value : GaussianDyadicScalar
  divisionCharge : ℕ
  radixRounds : ℕ
  deriving Repr, DecidableEq

/-- Compute the fraction once and read both charged division results. -/
def gaussianChargedBinaryExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianBinaryExpCharged :=
  let f := gaussianIntegerExpFraction a x B (b + 2)
  let realRun := gaussianChargedSignedDivision ((2 : ℤ) ^ b * f.numerator.1) f.denominator
  let imagRun := gaussianChargedSignedDivision ((2 : ℤ) ^ b * f.numerator.2) f.denominator
  ⟨(realRun.value.quotient, imagRun.value.quotient),
    realRun.charge + imagRun.charge, realRun.value.rounds + imagRun.value.rounds⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

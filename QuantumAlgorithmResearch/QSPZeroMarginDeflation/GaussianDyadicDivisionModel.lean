module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A shared binary long-division kernel for positive natural denominators.
The recursion reads one input bit at a time using Nat.binaryRec; it never calls
integer division by the supplied denominator. Rounds count radix steps, not
runtime bit operations or peak storage. Existing QSP producers are unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianNaturalDivisionRun where
  quotient : ℕ
  remainder : ℕ
  rounds : ℕ
  deriving Repr, DecidableEq

/-- Append the next input bit; at most one subtraction of D is required. -/
def gaussianDivisionStep (D : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) :
    GaussianNaturalDivisionRun :=
  let trial := Nat.bit bit r.remainder
  if D ≤ trial then ⟨Nat.bit true r.quotient, trial - D, r.rounds + 1⟩
  else ⟨Nat.bit false r.quotient, trial, r.rounds + 1⟩

/-- One shared quotient/remainder computation, visiting exactly the input bits. -/
def gaussianNaturalDivision (D n : ℕ) : GaussianNaturalDivisionRun :=
  Nat.binaryRec (motive := fun _ => GaussianNaturalDivisionRun) ⟨0, 0, 0⟩
    (fun bit _ r => gaussianDivisionStep D bit r) n

structure GaussianSignedDivisionRun where
  quotient : ℤ
  remainder : ℤ
  rounds : ℕ
  deriving Repr, DecidableEq

/-- A negative dividend with nonzero remainder needs a downward correction.
The zero-divisor branch matches Lean's total Int operations. -/
def gaussianSignedDivision (n : ℤ) (D : ℕ) : GaussianSignedDivisionRun :=
  if D = 0 then ⟨0, n, 0⟩ else
  let r := gaussianNaturalDivision D n.natAbs
  if 0 ≤ n then ⟨r.quotient, r.remainder, r.rounds⟩ else
  if r.remainder = 0 then ⟨-(r.quotient : ℤ), 0, r.rounds⟩ else
    ⟨-(r.quotient : ℤ) - 1, (D : ℤ) - r.remainder, r.rounds⟩

/-- Proof-only step operands, including the trial before conditional subtraction. -/
def gaussianDivisionStepWork (D : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) : List ℕ :=
  let out := gaussianDivisionStep D bit r
  [D, r.quotient, r.remainder, Nat.bit bit r.remainder, out.quotient, out.remainder]

/-- Recursive data audit; this trace is not allocated by the production kernel. -/
def gaussianNaturalDivisionWork (D n : ℕ) : List ℕ :=
  Nat.binaryRec (motive := fun _ => List ℕ) [D]
    (fun bit m previous => previous ++ gaussianDivisionStepWork D bit (gaussianNaturalDivision D m)) n

/-- The signed correction and its operands, in addition to all radix data. -/
def gaussianSignedDivisionWork (n : ℤ) (D : ℕ) : List ℤ :=
  if D = 0 then [n, 0] else
  let r := gaussianNaturalDivision D n.natAbs
  let out := gaussianSignedDivision n D
  (gaussianNaturalDivisionWork D n.natAbs).map Int.ofNat ++
    [n, -(r.quotient : ℤ), out.quotient, out.remainder, 1]

/-- The actual final downward rounding uses the binary quotient. -/
def gaussianBinaryRound (b : ℕ) (n : ℤ) (D : ℕ) : ℤ :=
  (gaussianSignedDivision ((2 : ℤ) ^ b * n) D).quotient

/-- A concrete consumer replaces only the two final exp divisions; the
fraction-free Taylor and square loops themselves are retained unchanged. -/
def gaussianBinaryDyadicExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianDyadicScalar :=
  let r := gaussianIntegerExpFraction a x B (b + 2)
  (gaussianBinaryRound b r.numerator.1 r.denominator,
    gaussianBinaryRound b r.numerator.2 r.denominator)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

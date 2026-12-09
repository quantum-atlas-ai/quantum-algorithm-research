module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Sequential numerical-word residency for actual radix multiplication and
long division. Suspended frames retain the tail input, shared operand and bit;
child scratch is released before the current step. Aliases may be counted
separately. Values, radix counters, signs and fixed tags are included. Fee/peak
instrumentation, pointers, allocator capacity and the internal implementation
of declared add/compare/shift scans are not a host-memory certificate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianPrimitiveLiveRun (α : Type) where
  previous : α
  peak : ℕ

def gaussianMulLiveStep (y tail : ℕ) (bit : Bool)
    (r : GaussianPrimitiveLiveRun GaussianNaturalMulRun) : GaussianPrimitiveLiveRun GaussianNaturalMulRun :=
  let doubled := r.previous.value + r.previous.value
  let chosen := if bit then y else 0
  let value := doubled + chosen
  let rounds := r.previous.rounds + 1
  let previous : GaussianNaturalMulRun := ⟨value, rounds,
    r.previous.charge + gaussianMulStepCharge y tail bit r.previous⟩
  let frame := tail.size + y.size + 4
  let step := tail.size + y.size + r.previous.value.size + doubled.size + chosen.size +
    value.size + r.previous.rounds.size + rounds.size + 12
  ⟨previous, max (frame + r.peak) step⟩

def gaussianNaturalMulLive (x y : ℕ) : GaussianPrimitiveLiveRun GaussianNaturalMulRun :=
  Nat.binaryRec (motive := fun _ => GaussianPrimitiveLiveRun GaussianNaturalMulRun)
    ⟨⟨0, 0, y.size + 1⟩, y.size + 4⟩
    (fun bit tail r => gaussianMulLiveStep y tail bit r) x

def gaussianSignedMulLive (x y : ℤ) : GaussianPrimitiveLiveRun GaussianBinaryMulRun :=
  let r := gaussianNaturalMulLive x.natAbs y.natAbs
  let value : ℤ := if x < 0 then (if y < 0 then r.previous.value else -(r.previous.value : ℤ))
    else (if y < 0 then -(r.previous.value : ℤ) else r.previous.value)
  let previous : GaussianBinaryMulRun := ⟨value, r.previous.rounds,
    r.previous.charge + 6 * (x.natAbs.size + y.natAbs.size + 2)⟩
  let inputs := x.natAbs.size + y.natAbs.size + 4
  ⟨previous, inputs + max r.peak
    (r.previous.value.size + value.natAbs.size + r.previous.rounds.size + 8)⟩

def gaussianDivisionLiveStep (D tail : ℕ) (bit : Bool)
    (r : GaussianPrimitiveLiveRun GaussianNaturalDivisionCharged) :
    GaussianPrimitiveLiveRun GaussianNaturalDivisionCharged :=
  let value := gaussianDivisionStep D bit r.previous.value
  let previous : GaussianNaturalDivisionCharged := ⟨value,
    r.previous.charge + gaussianDivisionStepCharge D tail bit r.previous.value⟩
  let frame := tail.size + D.size + 4
  let step := D.size + tail.size + r.previous.value.quotient.size + r.previous.value.remainder.size +
    (Nat.bit bit r.previous.value.remainder).size + value.quotient.size + value.remainder.size +
    r.previous.value.rounds.size + value.rounds.size + 16
  ⟨previous, max (frame + r.peak) step⟩

def gaussianNaturalDivisionLive (D n : ℕ) : GaussianPrimitiveLiveRun GaussianNaturalDivisionCharged :=
  Nat.binaryRec (motive := fun _ => GaussianPrimitiveLiveRun GaussianNaturalDivisionCharged)
    ⟨⟨⟨0, 0, 0⟩, D.size + 1⟩, D.size + 4⟩
    (fun bit tail r => gaussianDivisionLiveStep D tail bit r) n

def gaussianSignedDivisionLive (n : ℤ) (D : ℕ) : GaussianPrimitiveLiveRun GaussianSignedDivisionCharged :=
  if D = 0 then ⟨⟨⟨0, n, 0⟩, n.natAbs.size + 1⟩, 2 * n.natAbs.size + 8⟩ else
  let r := gaussianNaturalDivisionLive D n.natAbs
  let value : GaussianSignedDivisionRun :=
    if 0 ≤ n then ⟨r.previous.value.quotient, r.previous.value.remainder, r.previous.value.rounds⟩ else
    if r.previous.value.remainder = 0 then ⟨-(r.previous.value.quotient : ℤ), 0, r.previous.value.rounds⟩ else
      ⟨-(r.previous.value.quotient : ℤ) - 1, (D : ℤ) - r.previous.value.remainder, r.previous.value.rounds⟩
  let previous : GaussianSignedDivisionCharged := ⟨value,
    r.previous.charge + 6 * (n.natAbs.size + D.size + 2)⟩
  let inputs := n.natAbs.size + D.size + 4
  let correction := r.previous.value.quotient.size + r.previous.value.remainder.size +
    value.quotient.natAbs.size + value.remainder.natAbs.size + r.previous.value.rounds.size + 12
  ⟨previous, inputs + max r.peak correction⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

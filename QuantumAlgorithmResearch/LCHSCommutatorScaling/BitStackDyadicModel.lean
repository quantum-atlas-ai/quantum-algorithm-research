import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedModel
/-! Signed dyadic division by a real finite bit-stack program.
Tape 0 contains sign :: LSB magnitude; tape 1 is an explicitly supplied
unary precision clock (its bit values are ignored, its length is the exponent).
Tapes 2/3/4 are reverse scratch, output and the physically saved sign.
The negative path records whether a discarded bit was nonzero, increments
the remaining magnitude iff needed, then physically reverses/canonicalizes.
Thus this is Euclidean floor, not signed truncation. Input/clock production
and their preservation are separate obligations, not free instructions. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Every instruction reads or writes at most one physical bit. -/
def binarySignedDyadicProgram : Fin 26 → BitStackInstruction 26 5 :=
  ![.pop 0 1 1 3,
    .push 4 false 2,
    .pop 1 12 4 4,
    .push 4 true 5,
    .pop 0 2 2 2,
    .pop 1 12 6 6,
    .pop 0 5 5 7,
    .pop 1 9 8 8,
    .pop 0 7 7 7,
    .pop 0 10 10 11,
    .push 2 true 12,
    .push 2 false 9,
    .pop 0 15 13 14,
    .push 2 false 12,
    .push 2 true 12,
    .pop 2 19 15 18,
    .pop 2 19 17 18,
    .push 3 false 16,
    .push 3 true 16,
    .pop 4 20 20 21,
    .push 3 false 25,
    .pop 3 20 22 23,
    .push 3 false 24,
    .push 3 true 24,
    .push 3 true 25,
    .halt]

def binarySignedDyadicInput (neg : Bool) (xs clock : List Bool) :
    BitStackConfig 26 5 := ⟨0, ![neg::xs,clock,[],[],[]]⟩

/-- Specification of the physically generated canonical sign/magnitude. -/
def binarySignedDyadicOutput (z : ℤ) : BitStackConfig 26 5 :=
  ⟨25, ![[],[],[],decide (z < 0)::z.natAbs.bits,[]]⟩

/-- Linear primitive-step budget includes sign reads, clock consumption,
rounding carry, reversal, high-zero deletion and canonical sign output. -/
def binarySignedDyadicBudget (xs clock : List Bool) : ℕ :=
  8 * (xs.length + clock.length + 1) + 16

/-- Complete real-execution specification, with arbitrary clock digits,
padded/empty magnitudes and both signs; there is no exact-divisibility promise. -/
def BinarySignedDyadicContract : Prop :=
  ∀ (neg : Bool) (xs clock : List Bool),
    let z := binarySignedValue neg xs / (2 : ℤ)^clock.length
    let fuel := binarySignedDyadicBudget xs clock
    let input := binarySignedDyadicInput neg xs clock
    let run := bitStackRun binarySignedDyadicProgram fuel input
    run = binarySignedDyadicOutput z ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1 + z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z < 0) ∧
    (∀ i : Fin 5, i ≠ 3 → run.tapes i = []) ∧
    binarySignedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedDyadicProgram (fuel + extra) input =
        binarySignedDyadicOutput z) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedDyadicProgram k input) ≤
        xs.length + clock.length + 1 + fuel)

/-- The supplied integer encoding is a specification, not a free conversion. -/
def BinarySignedDyadicAllIntConsumer : Prop :=
  ∀ (x : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let run := bitStackRun binarySignedDyadicProgram
      (binarySignedDyadicBudget xs clock)
      (binarySignedDyadicInput (decide (x < 0)) xs clock)
    run = binarySignedDyadicOutput (x / (2 : ℤ)^clock.length) ∧
    binarySignedTapeValue (run.tapes 3) = x / (2 : ℤ)^clock.length

def BinarySignedDyadicPackage : Prop :=
  BinarySignedDyadicContract ∧ BinarySignedDyadicAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling

import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompareModel
/-! Generate a physical unary precision clock from an unsigned binary tape.
The eight-state machine decrements the LSB-first tape and pushes one literal
clock bit per successful decrement. Borrow markers are physical scratch bits.
A zero value, including arbitrary padding, is detected by actual scanning;
then scratch is drained. No integer decrement or repeat instruction executes.
The output length is the decoded input value, so the bound is output-sensitive,
not polynomial in the binary input length alone. The source is consumed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Input=0, generated clock=1, borrow scratch=2. Only single-bit primitives. -/
def binaryClockProgram : Fin 8 → BitStackInstruction 8 3 :=
  ![.pop 0 6 1 2,
    .push 2 true 0,
    .push 0 false 3,
    .pop 2 5 4 4,
    .push 0 true 3,
    .push 1 true 0,
    .pop 2 7 6 6,
    .halt]

def binaryClockInput (xs : List Bool) : BitStackConfig 8 3 :=
  ⟨0, ![xs,[],[]]⟩

/-- Specification only: every output bit is physically emitted by state 5. -/
def binaryClockOutput (p : ℕ) : BitStackConfig 8 3 :=
  ⟨7, ![[],List.replicate p true,[]]⟩

/-- Output-sensitive paid runtime, including final zero scan and cleanup. -/
def binaryClockBudget (xs : List Bool) : ℕ :=
  8*(binaryLSBValue xs+1)*(xs.length+1)+8

/-- Arbitrary padding and empty input are accepted without a length promise. -/
def BinaryClockGenerationContract : Prop :=
  ∀ xs : List Bool,
    let p := binaryLSBValue xs
    let fuel := binaryClockBudget xs
    let run := bitStackRun binaryClockProgram fuel (binaryClockInput xs)
    run = binaryClockOutput p ∧
    run.tapes 1 = List.replicate p true ∧
    (run.tapes 1).length = p ∧
    run.tapes 0 = [] ∧ run.tapes 2 = [] ∧
    binaryClockProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryClockProgram (fuel+extra) (binaryClockInput xs) =
        binaryClockOutput p) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryClockProgram k (binaryClockInput xs)) ≤
        xs.length+fuel)

/-- Canonical precision encoding is supplied; its production is not free. -/
def BinaryClockGenerationAllNatConsumer : Prop :=
  ∀ p : ℕ,
    let run := bitStackRun binaryClockProgram (binaryClockBudget p.bits)
      (binaryClockInput p.bits)
    run = binaryClockOutput p ∧ (run.tapes 1).length = p

def BinaryClockGenerationPackage : Prop :=
  BinaryClockGenerationContract ∧ BinaryClockGenerationAllNatConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling

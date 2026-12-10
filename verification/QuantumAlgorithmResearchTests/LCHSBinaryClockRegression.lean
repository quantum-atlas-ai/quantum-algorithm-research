import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClock
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSBinaryClock
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G67: generate the actual unary clock from binary precision. -/
def G67 : Prop :=
  (∀ xs : List Bool,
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
        xs.length+fuel)) ∧
  (∀ p : ℕ,
    let run := bitStackRun binaryClockProgram (binaryClockBudget p.bits)
      (binaryClockInput p.bits)
    run = binaryClockOutput p ∧ (run.tapes 1).length = p)


example : G67 := binary_stack_clock_generation_execution

/-- Empty and padded zero do not emit a spurious clock bit. -/
example :
    let r := bitStackRun binaryClockProgram 32 (binaryClockInput [])
    r.pc = 7 ∧ r.tapes 0 = [] ∧ r.tapes 1 = [] ∧ r.tapes 2 = [] := by decide

example :
    let r := bitStackRun binaryClockProgram 64 (binaryClockInput [false,false,false])
    r.pc = 7 ∧ r.tapes 0 = [] ∧ r.tapes 1 = [] ∧ r.tapes 2 = [] := by decide

/-- The numerical precision, not input length, determines clock length. -/
example :
    let r := bitStackRun binaryClockProgram 128 (binaryClockInput [true,false,true])
    r.pc = 7 ∧ r.tapes 1 = [true,true,true,true,true] ∧
      r.tapes 0 = [] ∧ r.tapes 2 = [] := by decide

/-- Borrow must traverse physical low zeros and tolerate high padding. -/
example :
    let r := bitStackRun binaryClockProgram 128
      (binaryClockInput [false,false,true,false,false])
    r.pc = 7 ∧ r.tapes 1 = [true,true,true,true] ∧
      r.tapes 0 = [] ∧ r.tapes 2 = [] := by decide

/-- Output is truly produced after initialization; it is not an input oracle. -/
example : (binaryClockInput [true,true,true]).tapes 1 = [] := rfl

example (p : ℕ) :
    let r := bitStackRun binaryClockProgram (binaryClockBudget p.bits) (binaryClockInput p.bits)
    r = binaryClockOutput p ∧ (r.tapes 1).length = p :=
  binary_stack_clock_generation_execution.2 p

/-- A one-bit precision value is not treated as a requested one-step fuel. -/
example :
    let r := bitStackRun binaryClockProgram 64 (binaryClockInput [true])
    r.pc = 7 ∧ r.tapes 1 = [true] := by decide

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_clock_generation_execution
end Qatlib.Tests.LCHSBinaryClock

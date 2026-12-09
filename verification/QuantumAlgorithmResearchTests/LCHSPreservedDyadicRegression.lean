import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicPreserve
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Qatlib.Tests.LCHSPreservedDyadic
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G65: actual input-preserving dyadic floor with paid copying and continuations. -/
def G65 : Prop :=
  (∀ (neg : Bool) (xs clock : List Bool),
    let z := binarySignedValue neg xs / (2 : ℤ)^clock.length
    let fuel := binaryPreservedDyadicBudget xs clock
    let input := binaryPreservedDyadicInput neg xs clock
    let run := bitStackRun binaryPreservedDyadicProgram fuel input
    run = binaryPreservedDyadicOutput neg xs clock z ∧
    run.tapes 0 = neg::xs ∧ run.tapes 1 = clock ∧
    binarySignedTapeValue (run.tapes 2) = z ∧
    (run.tapes 2).length = 1+z.natAbs.size ∧
    (run.tapes 2).headD false = decide (z<0) ∧
    (∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → run.tapes i = []) ∧
    binaryPreservedDyadicProgram run.pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryPreservedDyadicProgram (fuel+extra) input =
        binaryPreservedDyadicOutput neg xs clock z) ∧
    (∀ k : ℕ, (bitStackRun binaryPreservedDyadicProgram k input).tapes 7 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryPreservedDyadicProgram k input) ≤
        xs.length+clock.length+1+fuel)) ∧
  (∀ (x : ℤ) (clock : List Bool),
    let xs := x.natAbs.bits
    let neg := decide (x<0)
    let run := bitStackRun binaryPreservedDyadicProgram
      (binaryPreservedDyadicBudget xs clock) (binaryPreservedDyadicInput neg xs clock)
    run = binaryPreservedDyadicOutput neg xs clock (x / (2 : ℤ)^clock.length) ∧
    binarySignedTapeValue (run.tapes 2) = x / (2 : ℤ)^clock.length)

example : G65 := binary_stack_preserved_dyadic_execution

/-- Real copying preserves the source sign and clock, including arbitrary clock digits. -/
example :
    let out := bitStackRun binaryPreservedDyadicProgram 160
      (binaryPreservedDyadicInput true [true,true] [false])
    out.pc = 44 ∧ out.tapes 0 = [true,true,true] ∧ out.tapes 1 = [false] ∧
      out.tapes 2 = [true,false,true] ∧
      (∀ i : Fin 8, 3 ≤ i.val → out.tapes i = []) := by decide

/-- The retained source stays padded negative zero; only the returned quotient is canonical. -/
example :
    let out := bitStackRun binaryPreservedDyadicProgram 160
      (binaryPreservedDyadicInput true [false,false,false] [true,false])
    out.pc = 44 ∧ out.tapes 0 = [true,false,false,false] ∧
      out.tapes 1 = [true,false] ∧ out.tapes 2 = [false] := by decide

/-- Zero shift still performs both physical copies and preserves empty clock. -/
example :
    let out := bitStackRun binaryPreservedDyadicProgram 160
      (binaryPreservedDyadicInput true [false,true,true,false] [])
    out.pc = 44 ∧ out.tapes 0 = [true,false,true,true,false] ∧
      out.tapes 1 = [] ∧ out.tapes 2 = [true,false,true,true] := by decide

/-- Empty magnitude and overlong shift are legal, without changing retained input. -/
example :
    let out := bitStackRun binaryPreservedDyadicProgram 160
      (binaryPreservedDyadicInput true [] [false,true,false])
    out.pc = 44 ∧ out.tapes 0 = [true] ∧ out.tapes 1 = [false,true,false] ∧
      out.tapes 2 = [false] := by decide

example :
    let out := bitStackRun binaryPreservedDyadicProgram 160
      (binaryPreservedDyadicInput true [true] [false,true,false,true])
    out.pc = 44 ∧ out.tapes 0 = [true,true] ∧
      out.tapes 1 = [false,true,false,true] ∧ out.tapes 2 = [true,true] := by decide

/-- Every integer is handled by the same program, with no divisibility promise. -/
example (x : ℤ) (clock : List Bool) :
    let xs := x.natAbs.bits
    let neg := decide (x<0)
    let run := bitStackRun binaryPreservedDyadicProgram
      (binaryPreservedDyadicBudget xs clock) (binaryPreservedDyadicInput neg xs clock)
    run = binaryPreservedDyadicOutput neg xs clock (x / (2 : ℤ)^clock.length) ∧
    binarySignedTapeValue (run.tapes 2) = x / (2 : ℤ)^clock.length :=
  binary_stack_preserved_dyadic_execution.2 x clock

example (xs clock : List Bool) : binaryPreservedDyadicBudget xs clock =
    (5*(xs.length+1)+3)+(5*clock.length+3)+(binarySignedDyadicBudget xs clock+1) := by
  simp only [binaryPreservedDyadicBudget,binarySignedDyadicBudget]
  omega

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_preserved_dyadic_execution
end Qatlib.Tests.LCHSPreservedDyadic

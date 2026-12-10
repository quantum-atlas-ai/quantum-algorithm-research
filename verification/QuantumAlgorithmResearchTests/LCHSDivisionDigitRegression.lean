import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionDigit
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.LCHSDivisionDigit
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G73: actual restoring division digit, preserving the divisor and paying canonicalization. -/
def G73 : Prop :=
  ∀ (rs ds : List Bool) (b : Bool),
    let t := 2*binaryLSBValue rs+b.toNat
    let d := binaryLSBValue ds
    let q := decide (d ≤ t)
    let r := if d ≤ t then t-d else t
    let fuel := binaryDivisionDigitBudget rs ds
    let input := binaryDivisionDigitInput rs ds b
    let run := bitStackRun binaryDivisionDigitProgram fuel input
    run = binaryDivisionDigitOutput ds q r ∧
    run.tapes 1 = ds ∧ run.tapes 3 = [q] ∧
    binaryLSBValue (run.tapes 4) = r ∧ (run.tapes 4).length = r.size ∧
    (∀ i : Fin 10, i ≠ 1 → i ≠ 3 → i ≠ 4 → run.tapes i = []) ∧
    binaryDivisionDigitProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryDivisionDigitProgram (fuel+extra) input =
      binaryDivisionDigitOutput ds q r) ∧
    (∀ k : ℕ, (bitStackRun binaryDivisionDigitProgram k input).tapes 9 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryDivisionDigitProgram k input) ≤
        rs.length+ds.length+1+fuel) ∧
    (binaryLSBValue rs < d → q.toNat = t/d ∧ r = t%d ∧ r < d)

example : G73 := binary_stack_division_digit_execution

/-- Equality must subtract, with quotient digit one and zero remainder. -/
example :
    let run := bitStackRun binaryDivisionDigitProgram
      (binaryDivisionDigitBudget [true] [false,true,false])
      (binaryDivisionDigitInput [true] [false,true,false] false)
    run.tapes 1 = [false,true,false] ∧ run.tapes 3 = [true] ∧ run.tapes 4 = [] := by
  have h := (binary_stack_division_digit_execution [true] [false,true,false] false).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- The no-subtraction path still physically canonicalizes a padded zero. -/
example :
    let run := bitStackRun binaryDivisionDigitProgram
      (binaryDivisionDigitBudget [false,false] [true,false])
      (binaryDivisionDigitInput [false,false] [true,false] false)
    run.tapes 3 = [false] ∧ run.tapes 4 = [] ∧
      (∀ i : Fin 10, i ≠ 1 → i ≠ 3 → i ≠ 4 → run.tapes i = []) := by
  have h := (binary_stack_division_digit_execution [false,false] [true,false] false).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- r=2,d=3,b=1 gives t=5: one subtraction, quotient1, remainder2. -/
example : (binaryDivisionDigitOutput [true,true] true 2).tapes 4 = [false,true] := rfl
example :
    let run := bitStackRun binaryDivisionDigitProgram
      (binaryDivisionDigitBudget [false,true] [true,true])
      (binaryDivisionDigitInput [false,true] [true,true] true)
    run.tapes 3 = [true] ∧ run.tapes 4 = [false,true] := by
  have h := (binary_stack_division_digit_execution [false,true] [true,true] true).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Zero divisor has physical conditional-subtraction behavior, not a division claim. -/
example :
    let run := bitStackRun binaryDivisionDigitProgram (binaryDivisionDigitBudget [] [])
      (binaryDivisionDigitInput [] [] true)
    run.tapes 3 = [true] ∧ run.tapes 4 = [true] := by
  have h := (binary_stack_division_digit_execution [] [] true).1
  dsimp only at h ⊢
  rw [h]
  decide

example : binaryDivisionDigitProgram 3 = .pop 8 4 4 5 := rfl
example : binaryDivisionDigitProgram 4 = .push 3 false 49 := rfl
example : binaryDivisionDigitProgram 5 = .push 3 true 40 := rfl
example : binaryDivisionDigitProgram 66 = .pop 9 6 6 6 := rfl
example : binaryDivisionDigitProgram 6 = .halt := rfl
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_division_digit_execution
end Qatlib.Tests.LCHSDivisionDigit

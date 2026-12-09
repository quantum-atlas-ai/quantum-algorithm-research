import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivisionHorner
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.LCHSLongDivision
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G74: full positive-divisor long division with actual MSB scanning and quadratic bit cost. -/
def G74 : Prop :=
  (∀ (xs ds : List Bool), 0 < binaryLSBValue ds →
    let a := binaryLSBValue xs
    let d := binaryLSBValue ds
    let fuel := binaryLongDivisionBudget xs ds
    let input := binaryLongDivisionInput xs ds
    let run := bitStackRun binaryLongDivisionProgram fuel input
    run = binaryLongDivisionOutput ds (a/d) (a%d) ∧
    run.tapes 1 = ds ∧
    binaryLSBValue (run.tapes 3) = a/d ∧ binaryLSBValue (run.tapes 2) = a%d ∧
    (run.tapes 3).length = (a/d).size ∧ (run.tapes 2).length = (a%d).size ∧
    a = d*binaryLSBValue (run.tapes 3)+binaryLSBValue (run.tapes 2) ∧
    binaryLSBValue (run.tapes 2) < d ∧
    (∀ i : Fin 14, i ≠ 1 → i ≠ 2 → i ≠ 3 → run.tapes i = []) ∧
    binaryLongDivisionProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryLongDivisionProgram (fuel+extra) input =
      binaryLongDivisionOutput ds (a/d) (a%d)) ∧
    (∀ k : ℕ, (bitStackRun binaryLongDivisionProgram k input).tapes 13 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binaryLongDivisionProgram k input) ≤
        xs.length+ds.length+fuel)) ∧
  (∀ (a d : ℕ), 0 < d →
    let run := bitStackRun binaryLongDivisionProgram (binaryLongDivisionBudget a.bits d.bits)
      (binaryLongDivisionInput a.bits d.bits)
    run = binaryLongDivisionOutput d.bits (a/d) (a%d) ∧
    binaryLSBValue (run.tapes 3) = a/d ∧ binaryLSBValue (run.tapes 2) = a%d)

example : G74 := binary_stack_long_division_execution

/-- 13/3=4 remainder1, retaining a padded divisor verbatim. -/
example :
    let r := bitStackRun binaryLongDivisionProgram
      (binaryLongDivisionBudget [true,false,true,true] [true,true,false])
      (binaryLongDivisionInput [true,false,true,true] [true,true,false])
    r.tapes 1 = [true,true,false] ∧ r.tapes 2 = [true] ∧
      r.tapes 3 = [false,false,true] ∧
      (∀ i : Fin 14, i ≠ 1 → i ≠ 2 → i ≠ 3 → r.tapes i = []) := by
  have h := (binary_stack_long_division_execution.1
    [true,false,true,true] [true,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Exact divisibility does not create a spurious nonzero remainder. -/
example :
    let r := bitStackRun binaryLongDivisionProgram
      (binaryLongDivisionBudget [false,false,true,true] [true,true])
      (binaryLongDivisionInput [false,false,true,true] [true,true])
    r.tapes 2 = [] ∧ r.tapes 3 = [false,false,true] := by
  have h := (binary_stack_long_division_execution.1
    [false,false,true,true] [true,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Empty dividend, and divisor larger than a nonempty padded dividend. -/
example :
    let r := bitStackRun binaryLongDivisionProgram (binaryLongDivisionBudget [] [false,true,false])
      (binaryLongDivisionInput [] [false,true,false])
    r.tapes 2 = [] ∧ r.tapes 3 = [] ∧ r.tapes 1 = [false,true,false] := by
  have h := (binary_stack_long_division_execution.1 [] [false,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

example :
    let r := bitStackRun binaryLongDivisionProgram
      (binaryLongDivisionBudget [false,true,false] [true,false,true])
      (binaryLongDivisionInput [false,true,false] [true,false,true])
    r.tapes 2 = [false,true] ∧ r.tapes 3 = [] := by
  have h := (binary_stack_long_division_execution.1
    [false,true,false] [true,false,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

example : binaryLongDivisionProgram 3 = .pop 4 15 4 5 := rfl
example : binaryLongDivisionProgram 25 = .pop 13 6 6 6 := rfl
example : binaryLongDivisionProgram 85 = .pop 12 25 25 25 := rfl
example : binaryLongDivisionProgram 99 = .pop 0 103 99 102 := rfl
example : binaryLongDivisionProgram 103 = .pop 13 18 18 18 := rfl
example : binaryLongDivisionProgram 18 = .halt := rfl

/-- The actual unsigned output needs a negative, non-divisible correction. -/
example : signedQuotientFromUnsigned (-7)
    (binaryLSBValue ((unsignedMagnitudeDivisionRun (-7) 3).tapes 3))
    (binaryLSBValue ((unsignedMagnitudeDivisionRun (-7) 3).tapes 2)) = -3 := by
  simpa using actual_unsigned_division_signed_spec (-7) 3 (by decide)

/-- Divisible negative input does not receive an extra decrement. -/
example : signedQuotientFromUnsigned (-6)
    (binaryLSBValue ((unsignedMagnitudeDivisionRun (-6) 3).tapes 3))
    (binaryLSBValue ((unsignedMagnitudeDivisionRun (-6) 3).tapes 2)) = -2 := by
  simpa using actual_unsigned_division_signed_spec (-6) 3 (by decide)

open QuantumAlgorithmResearch.DenseHistory in
example (F : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    let x := z.re*(F : ℤ)
    let y := z.im*(F : ℤ)
    let ur := unsignedMagnitudeDivisionRun x z.den
    let ui := unsignedMagnitudeDivisionRun y z.den
    (signedQuotientFromUnsigned x (binaryLSBValue (ur.tapes 3)) (binaryLSBValue (ur.tapes 2)),
      signedQuotientFromUnsigned y (binaryLSBValue (ui.tapes 3)) (binaryLSBValue (ui.tapes 2))) =
        integerHornerRound F z := integer_horner_unsigned_division_bridge F z hd

example (x y : ℤ) (d : ℕ) :
    binaryLongDivisionBudget x.natAbs.bits d.bits +
      binaryLongDivisionBudget y.natAbs.bits d.bits =
        128*(x.natAbs.size+y.natAbs.size+2)*(d.size+1)+128 :=
  unsigned_division_two_call_budget x y d

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_long_division_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.signed_floor_from_magnitude
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.actual_unsigned_division_signed_spec
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_unsigned_division_bridge
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.unsigned_division_two_call_budget
end Qatlib.Tests.LCHSLongDivision

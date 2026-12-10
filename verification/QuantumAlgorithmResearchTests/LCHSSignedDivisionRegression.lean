import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivisionHorner
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.LCHSSignedDivision
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G75: actual signed floor division with paid remainder scan, carry and zero normalization. -/
def G75 : Prop :=
  (∀ (neg : Bool) (xs ds : List Bool), 0 < binaryLSBValue ds →
    let z := binarySignedValue neg xs / (binaryLSBValue ds : ℤ)
    let fuel := binarySignedDivisionBudget xs ds
    let input := binarySignedDivisionInput neg xs ds
    let run := bitStackRun binarySignedDivisionProgram fuel input
    run = binarySignedDivisionOutput ds z ∧ run.tapes 1 = ds ∧
    binarySignedTapeValue (run.tapes 3) = z ∧
    (run.tapes 3).length = 1+z.natAbs.size ∧
    (run.tapes 3).headD false = decide (z<0) ∧
    (∀ i : Fin 15, i ≠ 1 → i ≠ 3 → run.tapes i = []) ∧
    binarySignedDivisionProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySignedDivisionProgram (fuel+extra) input =
      binarySignedDivisionOutput ds z) ∧
    (∀ k : ℕ, (bitStackRun binarySignedDivisionProgram k input).tapes 14 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySignedDivisionProgram k input) ≤
        xs.length+ds.length+1+fuel)) ∧
  (∀ (x : ℤ) (ds : List Bool), 0 < binaryLSBValue ds →
    let run := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget x.natAbs.bits ds)
      (binarySignedDivisionInput (decide (x<0)) x.natAbs.bits ds)
    run = binarySignedDivisionOutput ds (x / (binaryLSBValue ds : ℤ)) ∧
    binarySignedTapeValue (run.tapes 3) = x / (binaryLSBValue ds : ℤ))

example : G75 := binary_stack_signed_division_execution

/-- Non-power-of-two divisor and padded source: floor(-7/3) = -3. -/
example :
    let r := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget [true,true,true,false] [true,true,false])
      (binarySignedDivisionInput true [true,true,true,false] [true,true,false])
    r.tapes 3 = [true,true,true] ∧ r.tapes 1 = [true,true,false] ∧
      (∀ i : Fin 15, i ≠ 1 → i ≠ 3 → r.tapes i = []) := by
  have h := (binary_stack_signed_division_execution.1 true
    [true,true,true,false] [true,true,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Exact negative division must not apply the nonzero-remainder correction. -/
example :
    let r := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget [false,true,true] [true,true])
      (binarySignedDivisionInput true [false,true,true] [true,true])
    r.tapes 3 = [true,false,true] := by
  have h := (binary_stack_signed_division_execution.1 true
    [false,true,true] [true,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Magnitude smaller than the divisor: the physical negative result is -1. -/
example :
    let r := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget [true] [true,true])
      (binarySignedDivisionInput true [true] [true,true])
    r.tapes 3 = [true,true] := by
  have h := (binary_stack_signed_division_execution.1 true [true] [true,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Correction propagates through every one in the unsigned quotient: -31/2=-16. -/
example :
    let r := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget [true,true,true,true,true] [false,true])
      (binarySignedDivisionInput true [true,true,true,true,true] [false,true])
    r.tapes 3 = [true,false,false,false,false,true] := by
  have h := (binary_stack_signed_division_execution.1 true
    [true,true,true,true,true] [false,true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Padded negative zero becomes canonical positive zero, retaining the padded divisor. -/
example :
    let r := bitStackRun binarySignedDivisionProgram
      (binarySignedDivisionBudget [false,false] [true,true,false,false])
      (binarySignedDivisionInput true [false,false] [true,true,false,false])
    r.tapes 3 = [false] ∧ r.tapes 1 = [true,true,false,false] := by
  have h := (binary_stack_signed_division_execution.1 true
    [false,false] [true,true,false,false] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Empty magnitudes also reach a physically produced zero. -/
example (neg : Bool) :
    let r := bitStackRun binarySignedDivisionProgram (binarySignedDivisionBudget [] [true])
      (binarySignedDivisionInput neg [] [true])
    r.tapes 3 = [false] := by
  have h := (binary_stack_signed_division_execution.1 neg [] [true] (by decide)).1
  dsimp only at h ⊢
  rw [h]
  cases neg <;> decide

example : binarySignedDivisionProgram 0 = .pop 0 15 15 119 := rfl
example : binarySignedDivisionProgram 3 = .pop 2 9 3 4 := rfl
example : binarySignedDivisionProgram 5 = .pop 3 6 6 7 := rfl
example : binarySignedDivisionProgram 14 = .halt := rfl

/-- The positive branch is also a real run, not a separate arithmetic decoder. -/
example : binarySignedTapeValue ((signedPositiveDivisionRun 17 3).tapes 3) = 5 := by
  simpa using (integer_positive_division_actual_run 17 3 (by decide)).2

open QuantumAlgorithmResearch.DenseHistory

/-- Both supplied-input signed outputs genuinely consume the Horner interface. -/
example (F : ℕ) (z : IntegerHornerRecord) (hd : 0 < z.den) :
    let ur := signedPositiveDivisionRun (z.re*(F : ℤ)) z.den
    let ui := signedPositiveDivisionRun (z.im*(F : ℤ)) z.den
    ur = binarySignedDivisionOutput z.den.bits (integerHornerRound F z).1 ∧
    ui = binarySignedDivisionOutput z.den.bits (integerHornerRound F z).2 ∧
    (binarySignedTapeValue (ur.tapes 3),binarySignedTapeValue (ui.tapes 3)) =
      integerHornerRound F z := integer_horner_actual_signed_division_calls F z hd

example (x y : ℤ) (d : ℕ) :
    binarySignedDivisionBudget x.natAbs.bits d.bits +
      binarySignedDivisionBudget y.natAbs.bits d.bits =
        128*(x.natAbs.size+y.natAbs.size+2)*(d.size+1) +
          4*(x.natAbs.size+y.natAbs.size)+2*d.size+152 :=
  signed_division_two_call_budget x y d

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_signed_division_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_positive_division_actual_run
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.integer_horner_actual_signed_division_calls
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.signed_division_two_call_budget
end Qatlib.Tests.LCHSSignedDivision

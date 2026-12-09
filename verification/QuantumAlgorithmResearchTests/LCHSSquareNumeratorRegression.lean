import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumerator
set_option backward.isDefEq.respectTransparency false
/-! Independent complete G69 type and actual primitive execution boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
namespace Qatlib.Tests.LCHSSquareNumerator
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G69: actual shared-register formation of both square numerators. -/
def G69 : Prop :=
  (∀ (nx ny : Bool) (xs ys : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let a := x*x-y*y
    let b := x*y+x*y
    let fuel := binarySquareNumeratorBudget xs ys
    let input := binarySquareNumeratorInput nx ny xs ys
    let run := bitStackRun binarySquareNumeratorProgram fuel input
    run = binarySquareNumeratorOutput nx ny xs ys a b ∧
    run.tapes 0 = nx::xs ∧ run.tapes 1 = ny::ys ∧
    (binarySignedTapeValue (run.tapes 2),binarySignedTapeValue (run.tapes 3)) = (a,b) ∧
    (run.tapes 2).length = 1+a.natAbs.size ∧
    (run.tapes 3).length = 1+b.natAbs.size ∧
    (∀ i : Fin 16, 4 ≤ i.val → run.tapes i = []) ∧
    binarySquareNumeratorProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareNumeratorProgram (fuel+extra) input =
      binarySquareNumeratorOutput nx ny xs ys a b) ∧
    (∀ k : ℕ, (bitStackRun binarySquareNumeratorProgram k input).tapes 15 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareNumeratorProgram k input) ≤
        xs.length+ys.length+2+fuel)) ∧
  (∀ x y : ℤ,
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let nx := decide (x<0)
    let ny := decide (y<0)
    let run := bitStackRun binarySquareNumeratorProgram
      (binarySquareNumeratorBudget xs ys) (binarySquareNumeratorInput nx ny xs ys)
    run = binarySquareNumeratorOutput nx ny xs ys (x*x-y*y) (x*y+x*y) ∧
    (binarySignedTapeValue (run.tapes 2),binarySignedTapeValue (run.tapes 3)) =
      (x*x-y*y,x*y+x*y))

example : G69 := binary_stack_square_numerator_execution

/-- The real component is a subtraction, not an accidental ADD entry. -/
example :
    let out := bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget [true] [false,true])
      (binarySquareNumeratorInput false false [true] [false,true])
    out.pc = 842 ∧ out.tapes 0 = [false,true] ∧ out.tapes 1 = [false,false,true] ∧
    out.tapes 2 = [true,true,true] ∧ out.tapes 3 = [false,false,false,true] ∧
    (∀ i : Fin 16, 4 ≤ i.val → out.tapes i = []) := by
  have h := (binary_stack_square_numerator_execution.1 false false [true] [false,true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Mixed signs affect the cross product, not the two squares. -/
example :
    let out := bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget [true] [false,true])
      (binarySquareNumeratorInput true false [true] [false,true])
    out.pc = 842 ∧ out.tapes 2 = [true,true,true] ∧
      out.tapes 3 = [true,false,false,true] := by
  have h := (binary_stack_square_numerator_execution.1 true false [true] [false,true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Literal padded negative-zero sources survive, but outputs are canonical. -/
example :
    let out := bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget [false,false] [])
      (binarySquareNumeratorInput true true [false,false] [])
    out.pc = 842 ∧ out.tapes 0 = [true,false,false] ∧ out.tapes 1 = [true] ∧
      out.tapes 2 = [false] ∧ out.tapes 3 = [false] ∧
      (∀ i : Fin 16, 4 ≤ i.val → out.tapes i = []) := by
  have h := (binary_stack_square_numerator_execution.1 true true [false,false] []).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Cancellation clears the real numerator while retaining the imaginary one. -/
example :
    let out := bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget [false,true] [false,true])
      (binarySquareNumeratorInput false false [false,true] [false,true])
    out.pc = 842 ∧ out.tapes 2 = [false] ∧ out.tapes 3 = [false,false,false,false,true] := by
  have h := (binary_stack_square_numerator_execution.1 false false [false,true] [false,true]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- The complete source-value consumer has no sign, order or padding promise. -/
example (x y : ℤ) :
    let xs := x.natAbs.bits
    let ys := y.natAbs.bits
    let out := bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget xs ys)
      (binarySquareNumeratorInput (decide (x<0)) (decide (y<0)) xs ys)
    (binarySignedTapeValue (out.tapes 2),binarySignedTapeValue (out.tapes 3)) =
      (x*x-y*y,x*y+x*y) := (binary_stack_square_numerator_execution.2 x y).2

/-- The completed second square really transfers to SUB local state 1. -/
example : binarySquareNumeratorProgram 235 = .pop 15 415 415 415 := rfl

/-- The actual subtract entry pops the square-X operand with SUB continuations. -/
example : binarySquareNumeratorProgram 415 = .pop 7 418 418 419 := rfl

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_square_numerator_execution
end Qatlib.Tests.LCHSSquareNumerator

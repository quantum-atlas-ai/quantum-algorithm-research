import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareWriteback
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.LCHSSquareWriteback
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G71: actual in-place writeback, clean reusable work and paid source replacement. -/
def G71 : Prop :=
  (∀ (nx ny : Bool) (xs ys ps : List Bool),
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    let p := binaryLSBValue ps
    let a := (x*x-y*y)/(2 : ℤ)^p
    let b := (x*y+x*y)/(2 : ℤ)^p
    let fuel := binarySquareWritebackBudget xs ys ps
    let input := binarySquareWritebackInput nx ny xs ys ps
    let run := bitStackRun binarySquareWritebackProgram fuel input
    run = binarySquareWritebackOutput ps a b ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) = (a,b) ∧
    run.tapes 2 = ps ∧
    (run.tapes 0).length = 1+a.natAbs.size ∧
    (run.tapes 1).length = 1+b.natAbs.size ∧
    (∀ i : Fin 22, 3 ≤ i.val → run.tapes i = []) ∧
    binarySquareWritebackProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binarySquareWritebackProgram (fuel+extra) input =
      binarySquareWritebackOutput ps a b) ∧
    (∀ k : ℕ, (bitStackRun binarySquareWritebackProgram k input).tapes 21 = []) ∧
    (∀ k : ℕ, k ≤ fuel →
      bitStackStoredBits (bitStackRun binarySquareWritebackProgram k input) ≤
        xs.length+ys.length+ps.length+2+fuel)) ∧
  (∀ (x y : ℤ) (ps : List Bool),
    let run := bitStackRun binarySquareWritebackProgram
      (binarySquareWritebackBudget x.natAbs.bits y.natAbs.bits ps)
      (binarySquareWritebackInput (decide (x<0)) (decide (y<0))
        x.natAbs.bits y.natAbs.bits ps)
    run = binarySquareWritebackOutput ps
      ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps))
      ((x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)) ∧
    (binarySignedTapeValue (run.tapes 0),binarySignedTapeValue (run.tapes 1)) =
      ((x*x-y*y)/(2 : ℤ)^(binaryLSBValue ps),(x*y+x*y)/(2 : ℤ)^(binaryLSBValue ps)))

example : G71 := binary_stack_square_writeback_execution

/-- Source ports really become the new values; precision is retained. -/
example :
    let r := bitStackRun binarySquareWritebackProgram
      (binarySquareWritebackBudget [true] [false,true] [true,false])
      (binarySquareWritebackInput false false [true] [false,true] [true,false])
    r.tapes 0 = [true,false,true] ∧ r.tapes 1 = [false,false,true] ∧
      r.tapes 2 = [true,false] ∧ (∀ i : Fin 22, 3 ≤ i.val → r.tapes i = []) := by
  have h := (binary_stack_square_writeback_execution.1 false false
    [true] [false,true] [true,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Empty negative-zero magnitudes are overwritten with canonical positive zeros. -/
example :
    let r := bitStackRun binarySquareWritebackProgram (binarySquareWritebackBudget [] [] [])
      (binarySquareWritebackInput true true [] [] [])
    r.tapes 0 = [false] ∧ r.tapes 1 = [false] ∧ r.tapes 2 = [] := by
  have h := (binary_stack_square_writeback_execution.1 true true [] [] []).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- The final tapes are exactly a clean next-step input, not an abstract reset. -/
example (a b : ℤ) (ps : List Bool) :
    (binarySquareWritebackOutput ps a b).tapes =
      (binarySquareWritebackInput (decide (a<0)) (decide (b<0))
        a.natAbs.bits b.natAbs.bits ps).tapes := by
  funext i
  fin_cases i <;> rfl

example : binarySquareWritebackProgram 954 = .pop 21 955 955 955 := rfl
example : binarySquareWritebackProgram 955 = .pop 0 956 955 955 := rfl
example : binarySquareWritebackProgram 957 = .pop 5 958 957 957 := rfl
example : binarySquareWritebackProgram 958 = .pop 3 961 959 960 := rfl
example : binarySquareWritebackProgram 963 = .push 0 true 961 := rfl
example : binarySquareWritebackProgram 967 = .pop 6 970 968 969 := rfl
example : binarySquareWritebackProgram 970 = .halt := rfl

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_square_writeback_execution
end Qatlib.Tests.LCHSSquareWriteback

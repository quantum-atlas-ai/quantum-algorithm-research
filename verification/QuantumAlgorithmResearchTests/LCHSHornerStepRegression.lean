import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStep
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerStepConsumers
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Qatlib.Tests.LCHSHornerStep
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- G80: physical Horner record update, counter decrement and clean in-place writeback. -/
def G80 : Prop :=
  (∀ (nn na nb : Bool) (ns ds js as bs qs : List Bool),
    let n := binarySignedValue nn ns
    let a := binarySignedValue na as
    let b := binarySignedValue nb bs
    let j := binaryLSBValue js
    let q := j*binaryLSBValue ds*binaryLSBValue qs
    let ar := (q : ℤ)-n*b
    let br := n*a
    let fuel := binaryHornerStepBudget ns ds js as bs qs
    let input := binaryHornerStepInput nn na nb ns ds js as bs qs
    let run := bitStackRun binaryHornerStepProgram fuel input
    run = binaryHornerStepOutput nn ns ds (j-1) ar br q ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧
    binaryLSBValue (run.tapes 2) = j-1 ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (ar,br) ∧
    binaryLSBValue (run.tapes 5) = q ∧
    (run.tapes 2).length = (j-1).size ∧
    (run.tapes 3).length = 1+ar.natAbs.size ∧
    (run.tapes 4).length = 1+br.natAbs.size ∧
    (run.tapes 5).length = q.size ∧
    (∀ i : Fin 18, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerStepProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerStepProgram (fuel+extra) input =
      binaryHornerStepOutput nn ns ds (j-1) ar br q) ∧
    (∀ t : ℕ, (bitStackRun binaryHornerStepProgram t input).tapes 17 = []) ∧
    (∀ t : ℕ, t ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerStepProgram t input) ≤
        ns.length+ds.length+js.length+as.length+bs.length+qs.length+3+fuel)) ∧
  (∀ (N A B : ℤ) (D j Q : ℕ),
    let q := j*D*Q
    let run := bitStackRun binaryHornerStepProgram
      (binaryHornerStepBudget N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits)
      (binaryHornerStepInput (decide (N<0)) (decide (A<0)) (decide (B<0))
        N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits)
    run = binaryHornerStepOutput (decide (N<0)) N.natAbs.bits D.bits (j-1)
      ((q : ℤ)-N*B) (N*A) q ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      ((q : ℤ)-N*B,N*A) ∧ binaryLSBValue (run.tapes 5) = q)

example : G80 := binary_stack_horner_step_execution

/-- Signed Horner products are subtracted, not added: 42-(-2)*(-5)=32. -/
example :
    let z : IntegerHornerRecord := ⟨4,-5,7,0,0,0,0⟩
    let run := hornerStepMachineRun (-2) 3 2 z
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (32,-8) ∧
      binaryLSBValue (run.tapes 5) = 42 := by
  have h := (horner_step_machine_outputs (-2) 3 2 ⟨4,-5,7,0,0,0,0⟩).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- A zero counter saturates at zero; it is still a total arithmetic step. -/
example :
    let run := bitStackRun binaryHornerStepProgram
      (binaryHornerStepBudget [true] [true] [] [true] [true] [true])
      (binaryHornerStepInput false false false [true] [true] [] [true] [true] [true])
    binaryLSBValue (run.tapes 2) = 0 ∧
      (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (-1,1) := by
  have h := binary_stack_horner_step_execution.1 false false false
    [true] [true] [] [true] [true] [true]
  dsimp only at h ⊢
  rw [h.1]
  decide

/-- High-zero padding is accepted by the complete raw-input contract. -/
example :
    let run := bitStackRun binaryHornerStepProgram
      (binaryHornerStepBudget [true,false] [true,false] [true,true,false]
        [false,true,false] [true,false] [true,false])
      (binaryHornerStepInput true false false [true,false] [true,false] [true,true,false]
        [false,true,false] [true,false] [true,false])
    run.tapes 0 = [true,true,false] ∧ run.tapes 1 = [true,false] ∧
    binaryLSBValue (run.tapes 2) = 2 ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (4,-2) := by
  have h := binary_stack_horner_step_execution.1 true false false
    [true,false] [true,false] [true,true,false] [false,true,false] [true,false] [true,false]
  dsimp only at h ⊢
  rw [h.1]
  decide

/-- Negative-zero inputs lead to canonical outputs without imposing positivity. -/
example :
    let run := bitStackRun binaryHornerStepProgram (binaryHornerStepBudget [] [] [] [] [] [])
      (binaryHornerStepInput true true true [] [] [] [] [] [])
    run.tapes 0 = [true] ∧ run.tapes 2 = [] ∧
    run.tapes 3 = [false] ∧ run.tapes 4 = [false] ∧ run.tapes 5 = [] := by
  have h := (binary_stack_horner_step_execution.1 true true true [] [] [] [] [] []).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Whole output layout is a clean next-step input, not a free data reset. -/
example (N A B : ℤ) (D j Q : ℕ) :
    (binaryHornerStepOutput (decide (N<0)) N.natAbs.bits D.bits j A B Q).tapes =
      (binaryHornerStepInput (decide (N<0)) (decide (A<0)) (decide (B<0))
        N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits).tapes := by
  funext i
  fin_cases i <;> rfl

example : binaryHornerStepProgram 8 = .pop 17 9 9 9 := rfl
example : binaryHornerStepProgram 18 = .push 6 false 19 := rfl
example : binaryHornerStepProgram 30 = .pop 17 209 209 209 := rfl
example : binaryHornerStepProgram 812 = .pop 17 814 814 814 := rfl
example : binaryHornerStepProgram 814 = .pop 10 817 817 818 := rfl
example : binaryHornerStepProgram 831 = .pop 17 919 919 919 := rfl
example : binaryHornerStepProgram 919 = .pop 5 920 919 919 := rfl
example : binaryHornerStepProgram 927 = .push 6 true 928 := rfl
example : binaryHornerStepProgram 945 = .pop 17 946 946 946 := rfl
example : binaryHornerStepProgram 952 = .halt := rfl

example (N : ℤ) (D j : ℕ) (z : IntegerHornerRecord) :
    (binarySignedTapeValue ((hornerStepMachineRun N D j z).tapes 3),
      binarySignedTapeValue ((hornerStepMachineRun N D j z).tapes 4)) =
      (((j*D*z.den : ℕ) : ℤ)-N*z.im,N*z.re) :=
  (horner_step_machine_outputs N D j z).2.1

/-- Apply the public bound to every physical input width, not just its axiom list. -/
example (ns ds js xs ys qs : List Bool) (B : ℕ)
    (hn : ns.length ≤ B) (hd : ds.length ≤ B) (hj : js.length ≤ B)
    (hx : xs.length ≤ B) (hy : ys.length ≤ B) (hq : qs.length ≤ B) :
    binaryHornerStepBudget ns ds js xs ys qs ≤ 1024*(6*B+1)^2 :=
  horner_step_machine_budget_of_width ns ds js xs ys qs B hn hd hj hx hy hq

/-- A positive counter reaches zero while nonzero products cancel exactly. -/
example :
    let run := bitStackRun binaryHornerStepProgram
      (binaryHornerStepBudget [true] [true] [true] [true] [true] [true])
      (binaryHornerStepInput false false false [true] [true] [true] [true] [true] [true])
    binaryLSBValue (run.tapes 2) = 0 ∧
      (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (0,1) ∧
      binaryLSBValue (run.tapes 5) = 1 := by
  have h := binary_stack_horner_step_execution.1 false false false
    [true] [true] [true] [true] [true] [true]
  dsimp only at h ⊢
  rw [h.1]
  decide

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.binary_stack_horner_step_execution
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.horner_step_machine_outputs
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.horner_step_machine_budget_of_width
end Qatlib.Tests.LCHSHornerStep

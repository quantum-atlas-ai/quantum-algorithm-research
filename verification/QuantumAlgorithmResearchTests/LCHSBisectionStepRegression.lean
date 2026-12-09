import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionStep
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete independent bisection-body contract and both decision branches,
exact comparison boundary, literal padding and zero-field execution cases. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSBisectionStep
open QuantumAlgorithmResearch.LCHSCommutatorScaling

def G90 : Prop :=
  (∀ (ns ds ls fs : List Bool),
    let l := binaryLSBValue ls
    let f := binaryLSBValue fs
    let test := bisectionStepFlag ns ds ls fs
    let fuel := binaryBisectionStepBudget ns ds ls fs
    let input := binaryBisectionStepInput ns ds ls fs
    let run := bitStackRun binaryBisectionStepProgram fuel input
    run = binaryBisectionStepOutput ns ds ls fs ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧
    run.tapes 2 = test::ls ∧ run.tapes 3 = false::fs ∧
    binaryLSBValue (run.tapes 2) = (if test then 2*l+1 else 2*l) ∧
    binaryLSBValue (run.tapes 3) = 2*f ∧
    (run.tapes 2).length = ls.length+1 ∧ (run.tapes 3).length = fs.length+1 ∧
    (∀ i : Fin 17, 4 ≤ i.val → run.tapes i = []) ∧
    binaryBisectionStepProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryBisectionStepProgram (fuel+extra) input =
      binaryBisectionStepOutput ns ds ls fs) ∧
    (∀ j, (bitStackRun binaryBisectionStepProgram j input).tapes 16 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryBisectionStepProgram j input) ≤
      ns.length+ds.length+ls.length+fs.length+fuel)) ∧
  (∀ (N D L F : ℕ),
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget N.bits D.bits L.bits F.bits)
      (binaryBisectionStepInput N.bits D.bits L.bits F.bits)
    binaryLSBValue (run.tapes 2) =
      (if (2*L+1)^2*D ≤ N*(2*F)^2 then 2*L+1 else 2*L) ∧
    binaryLSBValue (run.tapes 3) = 2*F)

example : G90 := by
  unfold G90
  have h := binary_stack_bisection_step_execution
  unfold BinaryBisectionStepPackage BinaryBisectionStepContract BisectionStepAllNatConsumer at h
  with_reducible exact h

/-- True branch of the original squared comparison. -/
example :
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget (1 : ℕ).bits (2 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
      (binaryBisectionStepInput (1 : ℕ).bits (2 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
    binaryLSBValue (run.tapes 2) = 1 ∧ binaryLSBValue (run.tapes 3) = 2 := by
  have h := (binary_bisection_step_execution
    (1 : ℕ).bits (2 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- False branch after the first low bit, not a new initialized record. -/
example :
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits)
      (binaryBisectionStepInput (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits)
    binaryLSBValue (run.tapes 2) = 2 ∧ binaryLSBValue (run.tapes 3) = 4 := by
  have h := (binary_bisection_step_execution
    (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits (2 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Equality is accepted, as in integerDyadicBisection. -/
example :
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget (1 : ℕ).bits (4 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
      (binaryBisectionStepInput (1 : ℕ).bits (4 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
    binaryLSBValue (run.tapes 2) = 1 ∧ binaryLSBValue (run.tapes 3) = 2 := by
  have h := (binary_bisection_step_execution
    (1 : ℕ).bits (4 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Original padding is retained in low/scale and both source tapes. -/
example :
    let ns := [true,false]
    let ds := [false,true,false]
    let ls := [false,false]
    let fs := [true,false]
    let run := bitStackRun binaryBisectionStepProgram (binaryBisectionStepBudget ns ds ls fs)
      (binaryBisectionStepInput ns ds ls fs)
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = [true,false,false] ∧
      run.tapes 3 = [false,true,false] := by
  have h := (binary_bisection_step_execution
    [true,false] [false,true,false] [false,false] [true,false]).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- Zero fields are valid for the arithmetic body; no rational accuracy claim
is made for a zero denominator or zero current scale. -/
example :
    let run := bitStackRun binaryBisectionStepProgram (binaryBisectionStepBudget [] [] [] [])
      (binaryBisectionStepInput [] [] [] [])
    run.tapes 2 = [true] ∧ run.tapes 3 = [false] := by
  have h := (binary_bisection_step_execution [] [] [] []).1
  dsimp only at h ⊢
  rw [h]
  decide

/-- A zero raw denominator is outside the rational decoder bridge: the
integer comparison accepts 0≤0, whereas the rational bracket of 0/0=0 rejects
its first positive midpoint. The caller must execute its zero branch. -/
example :
    let run := bitStackRun binaryBisectionStepProgram
      (binaryBisectionStepBudget (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
      (binaryBisectionStepInput (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits)
    binaryLSBValue (run.tapes 2) = 1 ∧ (rationalSqrtBracket ((0 : ℚ)/0) 1).1 = 0 := by
  refine ⟨?_,?_⟩
  · have h := (binary_bisection_step_execution
      (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits (1 : ℕ).bits).1
    rw [h]
    decide
  · norm_num [rationalSqrtBracket]

#print axioms binary_stack_bisection_step_execution
end Qatlib.Tests.LCHSBisectionStep

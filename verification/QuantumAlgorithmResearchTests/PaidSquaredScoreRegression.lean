import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScore
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example : Fintype PaidSquaredScore.Slot := inferInstance
example : Fintype PaidSquaredScore.Label := inferInstance
example : Fintype PaidSquaredScore.Local := inferInstance

example (A B : RedundantPellSelection.Qubit) :
    ∃ last : PaidSquaredScore.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSquaredScore.program (PaidSquaredScore.initial A B) last
        (PaidSquaredScore.leafBudget A B false false +
          PaidSquaredScore.leafBudget A B false true +
          PaidSquaredScore.leafBudget A B true false +
          PaidSquaredScore.leafBudget A B true true +
          PaidFractionAdditionFromCodecs.budget
            (RedundantPellSelection.entry A B 0 0) (RedundantPellSelection.entry A B 0 1) +
          PaidFractionAdditionFromCodecs.budget
            (RedundantPellSelection.entry A B 1 0) (RedundantPellSelection.entry A B 1 1) +
          PaidFractionAdditionFromCodecs.budget
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (RedundantPellSelection.entry A B 0 0)
              (RedundantPellSelection.entry A B 0 1))
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (RedundantPellSelection.entry A B 1 0)
              (RedundantPellSelection.entry A B 1 1)) + 1) ∧
      last.l = none ∧
      last.stk (.final (.addition (.emit .output))) =
        (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse ∧
      (∀ row col component,
        last.stk (.leaf row col (.subtraction component PaidFractionSubtraction.sourceXSlot)) =
          (RedundantGridTable.encode (if component then
            (A (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).2 else
            (A (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).1)).reverse) ∧
      (∀ row col component,
        last.stk (.leaf row col (.subtraction component PaidFractionSubtraction.sourceYSlot)) =
          (RedundantGridTable.encode (if component then
            (B (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).2 else
            (B (PaidSquaredScore.idx row) (PaidSquaredScore.idx col)).1)).reverse) ∧
      (∀ row col, last.stk (.leaf row col PaidSquaredScore.leafOutput) = []) ∧
      (∀ row, last.stk (.rowAdd row PaidFractionAdditionFromCodecs.outputSlot) = []) := by
  refine ⟨⟨none, default, PaidSquaredScore.finalState A B⟩,
    ?_, rfl, ?_, PaidSquaredScore.source_preserved A B,
    PaidSquaredScore.candidate_preserved A B, ?_, ?_⟩
  · simpa only [PaidSquaredScore.budget, PaidSquaredScore.entryValue,
      PaidSquaredScore.partialValue, PaidSquaredScore.idx, Bool.false_eq_true,
      ite_false, ite_true] using PaidSquaredScore.source_exec A B
  · simpa only [PaidSquaredScore.outputSlot, PaidFractionAdditionFromCodecs.outputSlot] using
      PaidSquaredScore.output A B
  · intro row col
    simp [PaidSquaredScore.finalState, PaidSquaredScore.state, PaidSquaredScore.clearLeaves]
  · intro row
    simp [PaidSquaredScore.finalState, PaidSquaredScore.state, PaidSquaredScore.clearPartials]

example (row : Bool) :
    PaidSquaredScore.partialCode row .first = .leaf row false PaidSquaredScore.leafOutput := rfl
example (row : Bool) :
    PaidSquaredScore.partialCode row .second = .leaf row true PaidSquaredScore.leafOutput := rfl
example : PaidSquaredScore.finalCode .first =
    .rowAdd false PaidFractionAdditionFromCodecs.outputSlot := rfl
example : PaidSquaredScore.finalCode .second =
    .rowAdd true PaidFractionAdditionFromCodecs.outputSlot := rfl

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromCoordinates
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example : Fintype PaidEntryFromCoordinates.Slot := inferInstance
example : Fintype PaidEntryFromCoordinates.Label := inferInstance
example : Fintype PaidEntryFromCoordinates.Local := inferInstance

example (A B : RedundantPellSelection.Qubit) (i j : Fin 2) :
    ∃ last : PaidEntryFromCoordinates.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidEntryFromCoordinates.program
        (PaidEntryFromCoordinates.initial (A i j).1 (B i j).1 (A i j).2 (B i j).2)
        last (PaidEntryFromCoordinates.budget (A i j).1 (B i j).1 (A i j).2 (B i j).2) ∧
      last.l = none ∧
      last.stk (.entry (.addition (.emit .output))) =
        (RedundantGridTable.encode (RedundantPellSelection.entry A B i j)).reverse ∧
      last.stk (.subtraction false PaidFractionSubtraction.sourceXSlot) =
        (RedundantGridTable.encode (A i j).1).reverse ∧
      last.stk (.subtraction false PaidFractionSubtraction.sourceYSlot) =
        (RedundantGridTable.encode (B i j).1).reverse ∧
      last.stk (.subtraction true PaidFractionSubtraction.sourceXSlot) =
        (RedundantGridTable.encode (A i j).2).reverse ∧
      last.stk (.subtraction true PaidFractionSubtraction.sourceYSlot) =
        (RedundantGridTable.encode (B i j).2).reverse := by
  refine ⟨⟨none, default, PaidEntryFromCoordinates.finalState
    (A i j).1 (B i j).1 (A i j).2 (B i j).2⟩,
    PaidEntryFromCoordinates.source_exec _ _ _ _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [RedundantPellSelection.entry] using
      PaidEntryFromCoordinates.output (A i j).1 (B i j).1 (A i j).2 (B i j).2
  · exact PaidFractionSubtraction.sourceX (A i j).1 (B i j).1
  · exact PaidFractionSubtraction.sourceY (A i j).1 (B i j).1
  · exact PaidFractionSubtraction.sourceX (A i j).2 (B i j).2
  · exact PaidFractionSubtraction.sourceY (A i j).2 (B i j).2

example (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (PaidEntryFromCoordinates.initial a b c d).stk
      (.subtraction false PaidFractionSubtraction.sourceXSlot) =
      (RedundantGridTable.encode a).reverse := rfl

example (bank : Bool) :
    PaidEntryFromCoordinates.entryCode (.square bank (.inr 0)) =
      .subtraction bank PaidFractionSubtraction.outputSlot := rfl

example {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (i j : Fin 2) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidEntryFromCoordinates.program
      (PaidEntryFromCoordinates.initial (A i j).1 (B i j).1 (A i j).2 (B i j).2)
      ⟨none, default, PaidEntryFromCoordinates.finalState
        (A i j).1 (B i j).1 (A i j).2 (B i j).2⟩
      (2 * (10135 * (8 * b + 8 * c + 25) ^ 2 +
        524000000 * (8 * b + 8 * c + 25) ^ 3 + 11) +
        (10200000 * (16 * (b + c + 2) + 25) ^ 3 +
          100 * (16 * (b + c + 2) + 21) ^ 2 +
          524000000 * (32 * (b + c + 2) + 41) ^ 3 + 11) + 1) :=
  PaidEntryFromCoordinates.entry_source_exec hA hB i j

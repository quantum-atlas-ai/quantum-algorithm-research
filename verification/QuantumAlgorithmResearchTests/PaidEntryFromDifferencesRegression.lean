import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromDifferences
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    ∃ last : PaidEntryFromDifferences.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidEntryFromDifferences.program
        (PaidEntryFromDifferences.initial x y) last
        (PaidFractionSquare.budget x + PaidFractionSquare.budget y +
          PaidFractionMultiplicationAdditionHandoff.handoffBudget
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)).reverse +
          PaidFractionAdditionFullPipeline.budgetOfFractions
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y) + 1) ∧
      last.l = none ∧
      last.stk (.addition (.emit .output)) =
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y))).reverse ∧
      last.stk (.square false (.inr 0)) = (RedundantGridTable.encode x).reverse ∧
      last.stk (.square true (.inr 0)) = (RedundantGridTable.encode y).reverse ∧
      last.stk (.square false (.inl .output)) = [] ∧
      last.stk (.square true (.inl .output)) = [] ∧
      last.stk (.temp false) = [] ∧ last.stk (.temp true) = [] := by
  refine ⟨⟨none, default, PaidEntryFromDifferences.finalState x y⟩,
    PaidEntryFromDifferences.source_exec x y, rfl,
    PaidEntryFromDifferences.output x y, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rfl
  · rfl
  · simp [PaidEntryFromDifferences.finalState, PaidEntryFromDifferences.state,
      PaidEntryFromDifferences.squaresCleared]
  · simp [PaidEntryFromDifferences.finalState, PaidEntryFromDifferences.state,
      PaidEntryFromDifferences.squaresCleared]

example : PaidEntryFromDifferences.handoffCode .first =
    .square false (.inl .output) := rfl
example : PaidEntryFromDifferences.handoffCode .second =
    .square true (.inl .output) := rfl
example : PaidEntryFromDifferences.handoffCode .input =
    .addition (.pipe (.product (PaidFractionAdditionProducts.Slot.work
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))) := rfl

-- The physical input consists of the two materialized differences, not the
-- original coordinate fields. The output is the original selector's entry.
example (A B : RedundantPellSelection.Qubit) (i j : Fin 2) :
    ∃ last : PaidEntryFromDifferences.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidEntryFromDifferences.program
        (PaidEntryFromDifferences.initial
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2)) last
        (PaidEntryFromDifferences.budget
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2)) ∧
      last.l = none ∧
      last.stk (.addition (.emit .output)) =
        (RedundantGridTable.encode (RedundantPellSelection.entry A B i j)).reverse := by
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2
  refine ⟨⟨none, default, PaidEntryFromDifferences.finalState x y⟩,
    PaidEntryFromDifferences.source_exec x y, rfl, ?_⟩
  simpa only [RedundantPellSelection.entry] using PaidEntryFromDifferences.output x y

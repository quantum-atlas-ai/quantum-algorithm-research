import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixSquaredScore
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Exactly two original row-major matrix words; no preloaded fraction banks.
example (A B : RedundantPellSelection.Qubit) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMatrixSquaredScore.program
      (TM2.init PaidMatrixSquaredScore.rawSlot (MatrixCodec.encode A ++ MatrixCodec.encode B).reverse)
      ⟨none,default,PaidMatrixSquaredScore.finalState A B⟩
      (PaidMatrixPairInput.budget A B + PaidSquaredScore.budget A B + 1) :=
  PaidMatrixSquaredScore.source_exec A B

example (A B : RedundantPellSelection.Qubit) :
    PaidMatrixSquaredScore.finalState A B PaidMatrixSquaredScore.outputSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (RedundantPellSelection.entry A B 0 0)
          (RedundantPellSelection.entry A B 0 1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (RedundantPellSelection.entry A B 1 0)
          (RedundantPellSelection.entry A B 1 1)))).reverse :=
  PaidMatrixSquaredScore.output A B

example (A B : RedundantPellSelection.Qubit) (bank : MatrixCodec.Bank) :
    PaidMatrixSquaredScore.finalState A B
      (PaidMatrixSquaredScore.scoreCode (MatrixScoreBankRouting.inputSlot bank)) =
      (RedundantGridTable.encode (MatrixCodec.bankValue A B bank)).reverse :=
  PaidMatrixSquaredScore.input_preserved A B bank

-- This actual wrapper clears ALL retained input and arithmetic banks.
example (A B : RedundantPellSelection.Qubit) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
      (PaidResidualCompiler.program PaidMatrixSquaredScore.program PaidMatrixSquaredScore.outputSlot)
      (TM2.init (.body PaidMatrixSquaredScore.rawSlot) (MatrixCodec.pairInput A B).reverse)
      ⟨none,default,Function.update (fun _ => []) .output
        (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse⟩
      (PaidResidualCompiler.sourceBudget (K:=PaidMatrixSquaredScore.Slot)
        (MatrixCodec.pairInput A B) (RedundantGridTable.encode (RedundantPellSelection.squared A B))
        (PaidMatrixSquaredScore.budget A B)) :=
  PaidResidualCompiler.source_exec PaidMatrixSquaredScore.program PaidMatrixSquaredScore.rawSlot
    PaidMatrixSquaredScore.outputSlot _ _ _ default _
    (PaidMatrixSquaredScore.source_exec A B) (PaidMatrixSquaredScore.output A B)

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- A fixed candidate machine receives the actual suffix of the sole input.
-- No split matrix banks or candidate tape are supplied to this source.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (A B : MatrixCodec.Matrix) (tail : Bits) (time space : ℕ)
    (h : Runs M tail (MatrixCodec.encode B) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidIndexedScoreSource.program M)
      (TM2.init PaidIndexedScoreSource.rawSlot (MatrixCodec.encode A++tail).reverse)
      ⟨none,default,PaidIndexedScoreSource.finalState A B tail⟩
      (PaidIndexedScoreSource.budget A B tail time) :=
  PaidIndexedScoreSource.source_exec M A B tail time space h

example (A : MatrixCodec.Matrix) (tail : Bits) :
    PaidIndexedScoreSource.afterTail A tail (.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot)=tail.reverse :=
  PaidIndexedScoreSource.afterTail_call A tail Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot

-- The second parser reads the physical output of the preceding call.
example : PaidIndexedScoreSource.prefixCode true PaidMatrixPrefixInput.rawSlot=
    .call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot := rfl

example (A B : MatrixCodec.Matrix) (tail : Bits) (row col imag : Bool) :
    PaidIndexedScoreSource.afterB A B tail
        (.prefix false (PaidMatrixPrefixInput.bankSlot row col imag))=
      (RedundantGridTable.encode (MatrixCodec.coordinate A row col imag)).reverse :=
  PaidIndexedScoreSource.afterB_bank A B tail false row col imag
example (A B : MatrixCodec.Matrix) (tail : Bits) (row col imag : Bool) :
    PaidIndexedScoreSource.afterB A B tail
        (.prefix true (PaidMatrixPrefixInput.bankSlot row col imag))=
      (RedundantGridTable.encode (MatrixCodec.coordinate B row col imag)).reverse :=
  PaidIndexedScoreSource.afterB_bank A B tail true row col imag
example (A B : MatrixCodec.Matrix) (tail : Bits) (k : PaidSquaredScore.Slot) :
    PaidIndexedScoreSource.afterB A B tail (PaidIndexedScoreSource.scoreCode k)=
      (PaidSquaredScore.initial A B).stk k :=
  PaidIndexedScoreSource.score_input A B tail k

example (A B : MatrixCodec.Matrix) (tail : Bits) :
    PaidIndexedScoreSource.finalState A B tail PaidIndexedScoreSource.outputSlot=
      (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse :=
  PaidIndexedScoreSource.output A B tail

-- The real residual wrapper consumes the full returned ledger and pays to
-- clear every body stack. Its final state contains only the original score.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (A B : MatrixCodec.Matrix) (tail : Bits) (time space : ℕ)
    (h : Runs M tail (MatrixCodec.encode B) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
      (PaidResidualCompiler.program (PaidIndexedScoreSource.program M)
        PaidIndexedScoreSource.outputSlot)
      (TM2.init (.body PaidIndexedScoreSource.rawSlot) (MatrixCodec.encode A++tail).reverse)
      ⟨none,default,Function.update (fun _=>[]) .output
        (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse⟩
      (PaidResidualCompiler.sourceBudget (K:=PaidIndexedScoreSource.Slot)
        (MatrixCodec.encode A++tail)
        (RedundantGridTable.encode (RedundantPellSelection.squared A B))
        (PaidIndexedScoreSource.budget A B tail time)) :=
  PaidResidualCompiler.source_exec (PaidIndexedScoreSource.program M)
    PaidIndexedScoreSource.rawSlot PaidIndexedScoreSource.outputSlot
    (MatrixCodec.encode A++tail)
    (RedundantGridTable.encode (RedundantPellSelection.squared A B))
    (PaidIndexedScoreSource.budget A B tail time) default
    (PaidIndexedScoreSource.finalState A B tail)
    (PaidIndexedScoreSource.source_exec M A B tail time space h)
    (PaidIndexedScoreSource.output A B tail)

example : Fintype PaidIndexedScoreSource.Slot := inferInstance
example (q : ℕ) : Fintype (PaidIndexedScoreSource.Label q) := inferInstance
example : Fintype PaidIndexedScoreSource.Local := inferInstance

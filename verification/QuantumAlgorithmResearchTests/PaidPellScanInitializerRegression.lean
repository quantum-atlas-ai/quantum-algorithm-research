import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanInitializer
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The only physical input is the original matrix codec and original k field.
-- Each intermediate Runs is the contract of its fixed actual child machine;
-- no denominator, enumeration, seed record, bank or frame is an input tape.
example {qD qE qS : ℕ}
    (R : TM0.Machine TM.Symbol (Fin (qD+1))) (E : TM0.Machine TM.Symbol (Fin (qE+1)))
    (S : TM0.Machine TM.Symbol (Fin (qS+1))) (A : MatrixCodec.Matrix) (k : ℕ)
    (qWord pending seedRecord : Bits) (denTime enumTime seedTime : ℕ)
    (hD:Runs R (natBits k) qWord denTime denTime)
    (hE:Runs E qWord pending enumTime enumTime)
    (hS:Runs S (PaidPellScanInitializer.seedWord A k) seedRecord seedTime seedTime) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellScanInitializer.program R E S)
      (TM2.init PaidPellScanInitializer.rawSlot (MatrixCodec.encode A++natBits k).reverse)
      ⟨none,default,Function.update (fun _=>[]) PaidPellScanInitializer.outputSlot
        (framed (MatrixCodec.encode A)++(natBits k++(seedRecord++pending))).reverse⟩
      (PaidPellScanInitializer.budget A k qWord pending seedRecord denTime enumTime seedTime) :=
  PaidPellScanInitializer.source_exec R E S A k qWord pending seedRecord denTime enumTime seedTime hD hE hS

-- The actual constants form the original false/zero/zero/zero score input,
-- in the same matrix, sign, k and coordinate order as the original producer.
example (A : MatrixCodec.Matrix) (k : ℕ) : PaidPellScanInitializer.seedWord A k=
    IndexedScoreResources.input A false k 0 0 0 := by
  simp only [PaidPellScanInitializer.seedWord,PaidPellScanInitializer.seedCoordinates,
    PaidIndexedScoreInputPack.outputWord,IndexedScoreResources.input,PaidIndexedSignedMatrix.input,
    PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,List.append_assoc]
example : PaidPellScanInitializer.seedCoordinates=[false,false,false] := rfl
example : PaidPellScanInitializer.seedCoordinates.reverse=[false,false,false] := rfl

-- Runtime output words have their original direction; the pending stream is
-- forward inside the packed state, including empty and false-leading streams.
example (A : MatrixCodec.Matrix) (k : ℕ) (seedRecord pending : Bits) :
    PaidPellScanInitializer.finalState
      (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending)
      PaidPellScanInitializer.outputSlot=
      (framed (MatrixCodec.encode A)++(natBits k++(seedRecord++pending))).reverse :=
  PaidPellScanInitializer.output _
example (A : MatrixCodec.Matrix) (seedRecord tail : Bits) :
    PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits 0) seedRecord (false::tail)=
      framed (MatrixCodec.encode A)++([false]++(seedRecord++(false::tail))) := rfl
example (A : MatrixCodec.Matrix) (k : ℕ) (seedRecord : Bits) :
    PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord []=
      framed (MatrixCodec.encode A)++(natBits k++(seedRecord++[])) := rfl

example (word : Bits) : PaidPellScanInitializer.finalState word
    (.front PaidPellScanOriginalInput.contextSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word
    (.front PaidPellScanOriginalInput.precisionSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word (.copy true PaidWordCopy.outputSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word (.den Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word (.enumerate Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word (.seed Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot)=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example (word : Bits) : PaidPellScanInitializer.finalState word .pending=[] := by
  simp [PaidPellScanInitializer.finalState,PaidPellScanInitializer.outputSlot]
example : Fintype PaidPellScanInitializer.Slot := inferInstance
example (qD qE qS : ℕ) : Fintype (PaidPellScanInitializer.Label qD qE qS) := inferInstance
example : Fintype PaidPellScanInitializer.Local := inferInstance

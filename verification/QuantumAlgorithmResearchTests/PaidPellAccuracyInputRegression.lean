import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAccuracyInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
-- Sole original matrix/N input, one fixed scalar child, no prepared precision
-- or target bank. The actual source preserves the original matrix fields.
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) (A : MatrixCodec.Matrix) (N time : ℕ)
 (h:Runs M (natBits N) (natBits (PellGateParameters.firstIndex (32*N))) time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellAccuracyInput.program M)
  (TM2.init PaidPellAccuracyInput.rawSlot (MatrixCodec.encode A++natBits N).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellAccuracyInput.outputSlot
   (MatrixCodec.encode A++natBits (PellGateParameters.firstIndex (32*N))).reverse⟩
  (PaidPellAccuracyInput.budget A N time) := PaidPellAccuracyInput.source_exec M A N time h
example (word : Bits) (j : PaidPellAccuracyInput.Slot) (h:j≠PaidPellAccuracyInput.outputSlot) :
 PaidPellAccuracyInput.finalState word j=[] := by simp [PaidPellAccuracyInput.finalState,h]
example (word : Bits) : PaidPellAccuracyInput.finalState word PaidPellAccuracyInput.outputSlot=word.reverse :=
 PaidPellAccuracyInput.output_slot word
example (A : MatrixCodec.Matrix) (N time : ℕ) : PaidPellAccuracyInput.budget A N time=
 PaidPellScanOriginalInput.budget A N+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length time+
 PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits (PaidReciprocalPellIndex.index N)) [] []+1 := rfl
example : Fintype PaidPellAccuracyInput.Slot := inferInstance
example : Fintype PaidPellAccuracyInput.Local := inferInstance

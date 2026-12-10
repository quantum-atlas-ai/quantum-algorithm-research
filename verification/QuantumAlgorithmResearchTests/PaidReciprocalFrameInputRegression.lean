import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalFrameInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidReciprocalFrameInputRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational ReciprocalFrameData

/-- The three fixed child machines precede the original input. Auxiliary runs
are on the actual index/precision/frame words, with no prepared bank supplied. -/
example {qI qD qF : ℕ} (I : TM0.Machine Symbol (Fin (qI+1)))
 (D : TM0.Machine Symbol (Fin (qD+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (tI sI tD sD tF sF : ℕ)
 (hI:Runs I (natBits N) (natBits (index N)) tI sI)
 (hD:Runs D (natBits (index N)) (RedundantGridTable.encode (precision N)) tD sD)
 (hF:Runs F (OriginalFrameData.input rho (precision N) x) (OriginalFrameData.output rho (precision N) x) tF sF) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidReciprocalFrameInput.program I D F)
  (TM2.init PaidReciprocalFrameInput.rawSlot (natBits N++(RedundantGridTable.encode rho++VectorNormRadiusData.encode x)).reverse)
  ⟨none,default,PaidReciprocalFrameInput.finalState N rho x⟩ (PaidReciprocalFrameInput.budget N rho x tI tD tF) :=
 PaidReciprocalFrameInput.source_exec I D F N rho x tI sI tD sD tF sF hI hD hF

example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 PaidReciprocalFrameInput.finalState N rho x PaidReciprocalFrameInput.outputSlot=
 (OriginalFrameData.output rho (precision N) x++natBits (index N)).reverse :=
 PaidReciprocalFrameInput.output_only N rho x
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (s : PaidReciprocalFrameInput.Slot) (h:s≠PaidReciprocalFrameInput.outputSlot) :
 PaidReciprocalFrameInput.finalState N rho x s=[] := PaidReciprocalFrameInput.outside N rho x s h
example (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : PaidReciprocalFrameInput.input 0 rho x=
 natBits 0++(RedundantGridTable.encode rho++VectorNormRadiusData.encode x) := rfl
example (x : Vec) : VectorNormRadiusData.encode x=RedundantGridTable.encode (x 0)++
 (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)) := rfl
end QuantumAlgorithmResearchTests.PaidReciprocalFrameInputRegression

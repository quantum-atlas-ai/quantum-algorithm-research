import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorTripleInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidVectorTripleInputRegression

-- The fixed parser receives only the original twelve natural fields. Each
-- resulting coordinate bank contains the exact original fraction codec.
example (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidVectorTripleInput.program
  (TM2.init PaidVectorTripleInput.rawSlot
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).reverse)
  ⟨none,default,
   Function.update (Function.update (Function.update (fun _=>[]) (PaidVectorTripleInput.coordinateSlot 0)
    (RedundantGridTable.encode (x 0)).reverse) (PaidVectorTripleInput.coordinateSlot 1)
    (RedundantGridTable.encode (x 1)).reverse) (PaidVectorTripleInput.coordinateSlot 2)
    (RedundantGridTable.encode (x 2)).reverse⟩
  (20000*(1+(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length)^2) := by
 rw [←PaidVectorTripleInput.finalState_eq_updates x]
 exact PaidVectorTripleInput.source_exec x

example (x : VectorNormRadiusData.Vec) (i : Fin 3) :
 PaidVectorTripleInput.finalState x (PaidVectorTripleInput.coordinateSlot i)=(RedundantGridTable.encode (x i)).reverse :=
 PaidVectorTripleInput.coordinate_output x i
example (x : VectorNormRadiusData.Vec) (k : PaidVectorTripleInput.Slot)
 (h:∀i,k≠PaidVectorTripleInput.coordinateSlot i) : PaidVectorTripleInput.finalState x k=[] :=
 PaidVectorTripleInput.outside x k h
example (x : VectorNormRadiusData.Vec) : PaidVectorTripleInput.finalState x .reader=[] := rfl
example (x : VectorNormRadiusData.Vec) : PaidVectorTripleInput.finalState x .value=[] := rfl
example (x : VectorNormRadiusData.Vec) : PaidVectorTripleInput.budget x≤
 20000*(1+(VectorNormRadiusData.encode x).length)^2 := PaidVectorTripleInput.budget_bound x

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,3),(0,2),by decide⟩
def nonpalindrome : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(13,2),(8,1),by decide⟩
def sample : VectorNormRadiusData.Vec
 | 0=>cancelled | 1=>negativeDen | _=>nonpalindrome

example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidVectorTripleInput.program (PaidVectorTripleInput.initial sample)
 ⟨none,default,PaidVectorTripleInput.finalState sample⟩ (PaidVectorTripleInput.budget sample) :=
 PaidVectorTripleInput.source_exec sample
example : PaidVectorTripleInput.finalState sample (PaidVectorTripleInput.coordinateSlot 0)=
 (natBits 5++natBits 5++natBits 2++natBits 7).reverse := rfl
example : PaidVectorTripleInput.finalState sample (PaidVectorTripleInput.coordinateSlot 1)=
 (natBits 0++natBits 3++natBits 0++natBits 2).reverse := rfl
example : PaidVectorTripleInput.finalState sample (PaidVectorTripleInput.coordinateSlot 2)=
 (natBits 13++natBits 2++natBits 8++natBits 1).reverse := rfl
example : (PaidVectorTripleInput.initial sample).stk PaidVectorTripleInput.rawSlot=
 ((natBits 5++natBits 5++natBits 2++natBits 7)++
  ((natBits 0++natBits 3++natBits 0++natBits 2)++
   (natBits 13++natBits 2++natBits 8++natBits 1))).reverse := rfl

end QuantumAlgorithmResearchTests.PaidVectorTripleInputRegression

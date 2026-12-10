import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidCountVectorInputRegression

-- Sole thirteen-field input, fixed program, exact original four output banks.
example (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCountVectorInput.program
  (TM2.init PaidCountVectorInput.rawSlot
   (natBits j++(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).reverse)
  ⟨none,default,
   Function.update (Function.update (Function.update (Function.update (fun _=>[]) PaidCountVectorInput.countSlot (natBits j).reverse)
    (PaidCountVectorInput.coordinateSlot 0) (RedundantGridTable.encode (x 0)).reverse)
    (PaidCountVectorInput.coordinateSlot 1) (RedundantGridTable.encode (x 1)).reverse)
    (PaidCountVectorInput.coordinateSlot 2) (RedundantGridTable.encode (x 2)).reverse⟩
  (30000*(1+(natBits j++(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).length)^2) := by
 rw [←PaidCountVectorInput.finalState_eq_updates j x]
 exact PaidCountVectorInput.source_exec j x

example (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidCountVectorInput.finalState j x PaidCountVectorInput.countSlot=(natBits j).reverse :=
 PaidCountVectorInput.count_output j x
example (j : ℕ) (x : VectorNormRadiusData.Vec) (i : Fin 3) :
 PaidCountVectorInput.finalState j x (PaidCountVectorInput.coordinateSlot i)=(RedundantGridTable.encode (x i)).reverse :=
 PaidCountVectorInput.coordinate_output j x i
example (j : ℕ) (x : VectorNormRadiusData.Vec) (k : PaidCountVectorInput.Slot)
 (hj:k≠PaidCountVectorInput.countSlot) (hx:∀i,k≠PaidCountVectorInput.coordinateSlot i) :
 PaidCountVectorInput.finalState j x k=[] := PaidCountVectorInput.outside j x k hj hx
example (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidCountVectorInput.finalState j x (.front .parity)=[] := rfl
example (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidCountVectorInput.finalState j x (.front .tail)=[] := rfl
example (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidCountVectorInput.finalState j x (.vector .reader)=[] := rfl
example (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidCountVectorInput.budget j x≤30000*(1+(PaidCountVectorInput.input j x).length)^2 :=
 PaidCountVectorInput.budget_bound j x

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,3),(0,2),by decide⟩
def nonpalindrome : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(13,2),(8,1),by decide⟩
def sample : VectorNormRadiusData.Vec | 0=>cancelled | 1=>negativeDen | _=>nonpalindrome

-- Zero count is still a real natural codec, and both parity paths are consumed.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCountVectorInput.program (PaidCountVectorInput.initial 0 sample)
 ⟨none,default,PaidCountVectorInput.finalState 0 sample⟩ (PaidCountVectorInput.budget 0 sample) :=
 PaidCountVectorInput.source_exec 0 sample
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCountVectorInput.program (PaidCountVectorInput.initial 13 sample)
 ⟨none,default,PaidCountVectorInput.finalState 13 sample⟩ (PaidCountVectorInput.budget 13 sample) :=
 PaidCountVectorInput.source_exec 13 sample
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCountVectorInput.program (PaidCountVectorInput.initial 26 sample)
 ⟨none,default,PaidCountVectorInput.finalState 26 sample⟩ (PaidCountVectorInput.budget 26 sample) :=
 PaidCountVectorInput.source_exec 26 sample
example : PaidCountVectorInput.finalState 0 sample PaidCountVectorInput.countSlot=[false] := rfl
example : PaidCountVectorInput.finalState 13 sample PaidCountVectorInput.countSlot=(natBits 13).reverse := rfl
example : PaidCountVectorInput.finalState 13 sample (PaidCountVectorInput.coordinateSlot 0)=
 (natBits 5++natBits 5++natBits 2++natBits 7).reverse := rfl
example : PaidCountVectorInput.finalState 13 sample (PaidCountVectorInput.coordinateSlot 1)=
 (natBits 0++natBits 3++natBits 0++natBits 2).reverse := rfl
example : PaidCountVectorInput.finalState 13 sample (PaidCountVectorInput.coordinateSlot 2)=
 (natBits 13++natBits 2++natBits 8++natBits 1).reverse := rfl

end QuantumAlgorithmResearchTests.PaidCountVectorInputRegression

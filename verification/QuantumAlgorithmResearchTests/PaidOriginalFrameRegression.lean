import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidOriginalFrame
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidOriginalFrameRegression

-- Same fixed source before every original five-fraction input. Its only
-- output is the actually generated count/vector word for the later raw compose.
-- The auxiliary child runs do not supply intermediate banks to this entry.
example {qN qS qU : ℕ} (N : TM0.Machine Symbol (Fin (qN+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (U : TM0.Machine Symbol (Fin (qU+1)))
 (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) (tN sN tS sS tU sU : ℕ)
 (hNR:Runs N (VectorNormRadiusData.encode x) (VectorNormRadiusData.output x) tN sN)
 (hSecond:Runs S (VectorNormRadiusData.output x) (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) tS sS)
 (hFuel:Runs U (RedundantGridTable.encode rho++(RedundantGridTable.encode (OriginalFrameData.radiusFrac x)++RedundantGridTable.encode delta))
  (natBits (OriginalFrameData.count rho delta x)) tU sU) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidOriginalFrame.program N S U)
  (TM2.init PaidOriginalFrame.rawSlot
   ((RedundantGridTable.encode rho++RedundantGridTable.encode delta)++
    (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidOriginalFrame.outputSlot
   (natBits (OriginalFrameData.count rho delta x)++
    (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).reverse⟩
  (PaidOriginalFrame.budget rho delta x tN tS tU) :=
 PaidOriginalFrame.source_exec N S U rho delta x tN sN tS sS tU sU hNR hSecond hFuel

example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x PaidOriginalFrame.outputSlot=
 (natBits (OriginalFrameData.count rho delta x)++VectorNormRadiusData.encode x).reverse :=
 PaidOriginalFrame.output rho delta x

example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) (k : PaidOriginalFrame.Slot)
 (hk:k≠PaidOriginalFrame.outputSlot) : PaidOriginalFrame.finalState rho delta x k=[] :=
 PaidOriginalFrame.outside rho delta x k hk
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .rho)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .delta)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .reader)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .vector)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .pair)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .radius)=[] := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 PaidOriginalFrame.finalState rho delta x (.bank .count)=[] := rfl

-- The output count is exactly the original fuel, while the original vector
-- codecs, including noncanonical redundant fields, remain unchanged.
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : VectorNormRadiusData.Vec) :
 OriginalFrameData.frameInput rho delta x=natBits
  (RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta))++
  VectorNormRadiusData.encode x := by
 rw [OriginalFrameData.frameInput,OriginalFrameData.count_eq_fuel]
 rfl

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def nonpalindrome : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(13,2),(8,1),by decide⟩
def sample : VectorNormRadiusData.Vec | 0=>cancelled | 1=>negativeDen | _=>nonpalindrome
example {qN qS qU : ℕ} :
 (PaidOriginalFrame.initial cancelled negativeDen sample : PaidOriginalFrame.Config qN qS qU).stk PaidOriginalFrame.rawSlot=
 (((natBits 5++natBits 5++natBits 2++natBits 7)++(natBits 6++natBits 0++natBits 0++natBits 2))++
  ((natBits 5++natBits 5++natBits 2++natBits 7)++
   ((natBits 6++natBits 0++natBits 0++natBits 2)++(natBits 13++natBits 2++natBits 8++natBits 1)))).reverse := rfl

end QuantumAlgorithmResearchTests.PaidOriginalFrameRegression

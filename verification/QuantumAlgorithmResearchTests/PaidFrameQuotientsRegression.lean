import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameQuotients
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidFrameQuotientsRegression

-- Genuine sole-input source, not a supplied-quotient-bank or raw-machine claim.
-- Fixed child contracts are auxiliary and concern their actual produced words.
example {qC qS qV : ℕ} (C : TM0.Machine Symbol (Fin (qC+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (V : TM0.Machine Symbol (Fin (qV+1)))
 (j : ℕ) (y : VectorNormRadiusData.Vec) (tC sC tS sS : ℕ) (tV sV : Fin 3→ℕ)
 (hC:Runs C (natBits j++VectorNormRadiusData.encode y)
  (RedundantGridTable.encode (DirectionChartData.chartEndpoint y j)) tC sC)
 (hS:Runs S (RedundantGridTable.encode (y 2)) [RedundantOrder.negative (y 2)] tS sS)
 (hV:∀i,Runs V (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y i)++
  RedundantGridTable.encode (FrameMatrixData.divisionRight j y i))
  (RedundantGridTable.encode (FrameMatrixData.quotient j y i)) (tV i) (sV i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFrameQuotients.program C S V)
  (TM2.init PaidFrameQuotients.rawSlot (natBits j++VectorNormRadiusData.encode y).reverse)
  ⟨none,default,
   Function.update (Function.update (Function.update (Function.update (fun _=>[]) PaidFrameQuotients.r0Slot
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 0) (DirectionChartData.chartEndpoint y j))).reverse)
    PaidFrameQuotients.r1Slot
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 1) (DirectionChartData.chartEndpoint y j))).reverse)
    PaidFrameQuotients.majorSlot
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (DirectionChartData.chartEndpoint y j) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2))).reverse)
    PaidFrameQuotients.flagSlot [RedundantOrder.negative (y 2)]⟩
  (PaidFrameQuotients.budget j y tC tS tV) := by
 have h:=PaidFrameQuotients.source_exec C S V j y tC sC tS sS tV sV hC hS hV
 rw [PaidFrameQuotients.finalState_eq_updates] at h
 simpa only [FrameMatrixData.r0,FrameMatrixData.r1,FrameMatrixData.major,FrameMatrixData.D,
  FrameMatrixData.south,PaidFrameQuotients.initial,FrameMatrixData.input,DirectionChartData.input,
  VectorNormUpperResources.input] using h

example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameQuotients.finalState j y PaidFrameQuotients.r0Slot=
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 0) (DirectionChartData.chartEndpoint y j))).reverse :=
 PaidFrameQuotients.r0_output j y
example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameQuotients.finalState j y PaidFrameQuotients.r1Slot=
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 1) (DirectionChartData.chartEndpoint y j))).reverse :=
 PaidFrameQuotients.r1_output j y
example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameQuotients.finalState j y PaidFrameQuotients.majorSlot=
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (DirectionChartData.chartEndpoint y j) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2))).reverse :=
 PaidFrameQuotients.major_output j y
example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameQuotients.finalState j y PaidFrameQuotients.flagSlot=[RedundantOrder.negative (y 2)] :=
 PaidFrameQuotients.flag_output j y
example (j : ℕ) (y : VectorNormRadiusData.Vec) (k : PaidFrameQuotients.Slot)
 (h0:k≠PaidFrameQuotients.r0Slot) (h1:k≠PaidFrameQuotients.r1Slot)
 (hm:k≠PaidFrameQuotients.majorSlot) (hf:k≠PaidFrameQuotients.flagSlot) :
 PaidFrameQuotients.finalState j y k=[] := PaidFrameQuotients.outside j y k h0 h1 hm hf

example (j : ℕ) (y : VectorNormRadiusData.Vec) : PaidFrameQuotients.finalState j y (.bank .count)=[] := rfl
example (j : ℕ) (y : VectorNormRadiusData.Vec) : PaidFrameQuotients.finalState j y (.bank (.coordinate 2))=[] := rfl
example (j : ℕ) (y : VectorNormRadiusData.Vec) : PaidFrameQuotients.finalState j y (.bank .chart)=[] := rfl
example (j : ℕ) (y : VectorNormRadiusData.Vec) : PaidFrameQuotients.finalState j y (.bank .two)=[] := rfl

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : VectorNormRadiusData.Vec | 0=>cancelled | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 13 | _=>negativeDen
example : PaidFrameQuotients.finalState 0 sample PaidFrameQuotients.flagSlot=[true] := by decide
example : PaidFrameQuotients.finalState 13 (fun _=>cancelled) PaidFrameQuotients.flagSlot=[false] := by decide
example : PaidFrameQuotients.literalFee=122 := rfl

end QuantumAlgorithmResearchTests.PaidFrameQuotientsRegression

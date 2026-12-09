import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidChartUpper
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidChartUpperRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open DirectionChartData
example {qA qD qP qS : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (P : TM0.Machine Symbol (Fin (qP+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (j : ℕ) (y : VectorNormRadiusData.Vec) (tA sA tD sD tP sP tS sS : ℕ)
 (hA:Runs A (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (chartAbs y)) tA sA)
 (hD:Runs D (chartAddInput y) (RedundantGridTable.encode (chartSum y)) tD sD)
 (hP:Runs P (chartMulInput y) (RedundantGridTable.encode (chartSquare y)) tP sP)
 (hS:Runs S (chartScaledInput j y) (chartOutput j y) tS sS) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidChartUpper.program A D P S) (PaidChartUpper.initial j y)
  ⟨none,default,PaidChartUpper.finalState j y⟩ (PaidChartUpper.budget j y tA tD tP tS) :=
 PaidChartUpper.source_exec A D P S j y tA sA tD sD tP sP tS sS hA hD hP hS
example : PaidChartUpper.literalWord 0=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) := rfl
example : PaidChartUpper.literalWord 1=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) ∧
 PaidChartUpper.literalWord 2=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) := ⟨rfl,rfl⟩
example (j : ℕ) (y : VectorNormRadiusData.Vec) (k : PaidChartUpper.Slot) (h:k≠PaidChartUpper.outputSlot) :
 PaidChartUpper.finalState j y k=[] := PaidChartUpper.outside j y k h
example (y : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint y 0)=2 := by
 simp [chartEndpoint,ScaledDyadicSqrtData.endpoint,ScaledDyadicSqrtData.unitEndpoint,
  DyadicSqrtColdUpper.endpoint,DyadicSqrtData.trajectory,DyadicSqrtData.seed,PaidDyadicSqrtUpper.upper_value,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
end QuantumAlgorithmResearchTests.PaidChartUpperRegression

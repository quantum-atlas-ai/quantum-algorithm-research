import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFuelRatio
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidFuelRatioRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FuelRatioData

example {qD qA qM : ℕ} (D : TM0.Machine Symbol (Fin (qD+1)))
 (A : TM0.Machine Symbol (Fin (qA+1))) (M : TM0.Machine Symbol (Fin (qM+1)))
 (x : Vec) (tD sD tA sA tM sM : ℕ)
 (h1:Runs D (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 0))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 1) (x 0))) tD sD)
 (h2:Runs A (RedundantGridTable.encode (quotient x)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (quotient x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))) tA sA)
 (h3:Runs M (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)++RedundantGridTable.encode (plus x))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) (plus x))) tM sM)
 (h4:Runs D (RedundantGridTable.encode (scaled x)++RedundantGridTable.encode (x 2))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (scaled x) (x 2))) tD sD) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFuelRatio.program D A M) (PaidFuelRatio.initial x)
  ⟨none,default,PaidFuelRatio.finalState x⟩ (PaidFuelRatio.budget x tD tA tM) :=
 PaidFuelRatio.source_exec D A M x tD sD tA sA tM sM h1 h2 h3 h4

example : PaidFuelRatio.literalWord false=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) ∧
 PaidFuelRatio.literalFee false=82 := ⟨rfl,rfl⟩
example : PaidFuelRatio.literalWord true=RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) ∧
 PaidFuelRatio.literalFee true=226 := ⟨rfl,rfl⟩
example (x : Vec) : PaidFuelRatio.finalState x PaidFuelRatio.outputSlot=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 1) (x 0)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))) (x 2))).reverse :=
 PaidFuelRatio.output_only x
example (x : Vec) (s : PaidFuelRatio.Slot) (h:s≠PaidFuelRatio.outputSlot) : PaidFuelRatio.finalState x s=[] :=
 PaidFuelRatio.outside x s h
end QuantumAlgorithmResearchTests.PaidFuelRatioRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorNormRadius
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidVectorNormRadiusRegression

-- The original twelve stored fields are the only input. The child contracts
-- all refer to the very machines embedded in this one complete source program.
example {qS qA qD : ℕ}
 (S : TM0.Machine Symbol (Fin (qS+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (D : TM0.Machine Symbol (Fin (qD+1)))
 (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (tS sS tA sA : Fin 3→ℕ) (tD sD : Fin 5→ℕ)
 (hS:∀i,Runs S (RedundantGridTable.encode (x i))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (x i) (x i))) (tS i) (sS i))
 (hA:∀i,Runs A (RedundantGridTable.encode (x i))
  (RedundantGridTable.encode (VectorNormRadiusData.absFrac (x i))) (tA i) (sA i))
 (hD:∀i,Runs D
  (RedundantGridTable.encode (PaidVectorNormRadius.addInputLeft x i)++
   RedundantGridTable.encode (PaidVectorNormRadius.addInputRight x i))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
   (PaidVectorNormRadius.addInputLeft x i) (PaidVectorNormRadius.addInputRight x i))) (tD i) (sD i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidVectorNormRadius.program S A D)
  (TM2.init PaidVectorNormRadius.rawSlot
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidVectorNormRadius.outputSlot
   (RedundantGridTable.encode (VectorNormRadiusData.norm x)++
    RedundantGridTable.encode (VectorNormRadiusData.radius x)).reverse⟩
  (PaidVectorNormRadius.budget x tS tA tD) :=
 PaidVectorNormRadius.source_exec S A D x tS sS tA sA tD sD hS hA hD

-- Real control contains the literal-one writer, rather than assuming a bank.
example {qS qA qD : ℕ}
 (S : TM0.Machine Symbol (Fin (qS+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (D : TM0.Machine Symbol (Fin (qD+1))) :
 PaidVectorNormRadius.program S A D .literal =
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .one) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
   (.goto (fun _=>.add 4 default)) := rfl

end QuantumAlgorithmResearchTests.PaidVectorNormRadiusRegression

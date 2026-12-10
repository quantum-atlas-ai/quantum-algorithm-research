import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorDirection
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidVectorDirectionRegression

-- All thirteen fields are original runtime data; the only auxiliary premises
-- are contracts for the very two fixed machines actually embedded in the source.
example {qU qD : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tU sU : ℕ) (tD sD : Fin 3→ℕ)
 (hU:Runs U (natBits j++VectorNormRadiusData.encode x)
  (RedundantGridTable.encode (VectorNormUpperResources.endpoint x j)) tU sU)
 (hD:∀i,Runs D (RedundantGridTable.encode (x i)++RedundantGridTable.encode (VectorNormUpperResources.endpoint x j))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x i) (VectorNormUpperResources.endpoint x j))) (tD i) (sD i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidVectorDirection.program U D)
  (TM2.init PaidVectorDirection.rawSlot (natBits j++VectorNormRadiusData.encode x).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidVectorDirection.outputSlot
   (natBits j++VectorNormRadiusData.encode (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x i) (VectorNormUpperResources.endpoint x j))).reverse⟩
  (PaidVectorDirection.budget j x tU tD) := PaidVectorDirection.source_exec U D j x tU sU tD sD hU hD

-- The third quotient consumes the actual original norm upper; only the first
-- two use real copies. The source does not claim three free denominator banks.
example : PaidVectorDirection.denominatorBank 2=PaidVectorDirection.Bank.upper := rfl

end QuantumAlgorithmResearchTests.PaidVectorDirectionRegression

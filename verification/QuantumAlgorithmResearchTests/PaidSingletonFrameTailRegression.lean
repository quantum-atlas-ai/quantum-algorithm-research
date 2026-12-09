import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSingletonFrameTailRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational PaidSingletonFrameInput

-- Arbitrary actual child input and output: the old singleton program retains
-- both original fraction fields and pays the real child run and handoffs.
example {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1))) (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (tail out : Bits) (time space : ℕ) (hD:Runs D tail out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail) ⟨none,default,finalTail z rho out⟩
  (budgetTail z rho tail out time) := source_exec_tail D z rho tail out time space hD

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : SingletonFrameData.Vec) :
 outputTail z rho (SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x)) =
 SingletonFrameData.input z rho (SingletonCoinPrefixData.bit a bits) x := rfl

-- This consumes the actual coin prefix machine, including its actual tail;
-- the extracted Bool is not supplied to the parent as an input or premise.
example : ∃ (q : ℕ) (P : SingletonCoinPrefixResources.Constants) (coef : ℕ)
 (D : TM0.Machine Symbol (Fin (q+1))),0<coef ∧
 ∀ (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : ℕ) (bits : Reg a) (x : SingletonFrameData.Vec),
 let tail:=SingletonCoinPrefixData.input a bits (VectorNormRadiusData.encode x)
 let out:=SingletonCoinPrefixData.output a bits (VectorNormRadiusData.encode x)
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail) ⟨none,default,finalTail z rho out⟩
  (budgetTail z rho tail out (coef*SingletonCoinPrefixResources.sizeBudget P tail.length)) := by
 obtain ⟨q,P,coef,D,hcoef,hD⟩:=SingletonCoinPrefixResources.raw_prefix
 refine ⟨q,P,coef,D,hcoef,?_⟩
 intro z rho a bits x
 exact source_exec_tail D z rho _ _ _ _ (hD a bits (VectorNormRadiusData.encode x))

example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (out : Bits) :
 finalTail z rho out outputSlot=(outputTail z rho out).reverse := outputTail_only z rho out
example (z rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (out : Bits) (k : Slot) (h:k≠outputSlot) :
 finalTail z rho out k=[] := outsideTail z rho out k h
end QuantumAlgorithmResearchTests.PaidSingletonFrameTailRegression

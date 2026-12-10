import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSecond
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidGaussianSecondRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode a++RedundantGridTable.encode b) (RedundantGridTable.encode b)
  (coef*(1+(RedundantGridTable.encode a++RedundantGridTable.encode b).length)^2)
  (coef*(1+(RedundantGridTable.encode a++RedundantGridTable.encode b).length)^2) := PaidGaussianSecond.raw_second

def redundantZero : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
example : PaidGaussianSecond.finalState redundantZero PaidGaussianSecond.outputSlot=
 (natBits 7++(natBits 7++(natBits 2++natBits 9))).reverse := rfl
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianSecond.program
 (PaidGaussianSecond.initial (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) redundantZero) ⟨none,default,PaidGaussianSecond.finalState redundantZero⟩
 (PaidGaussianSecond.budget (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) redundantZero) := PaidGaussianSecond.source_exec _ _
example (b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : PaidGaussianSecond.Slot) (h:s≠PaidGaussianSecond.outputSlot) :
 PaidGaussianSecond.finalState b s=[] := PaidGaussianSecond.outside b s h
example (a b : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode b).length≤(RedundantGridTable.encode a++RedundantGridTable.encode b).length :=
 PaidGaussianSecond.output_length a b
end QuantumAlgorithmResearchTests.PaidGaussianSecondRegression

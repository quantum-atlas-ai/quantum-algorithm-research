import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicTailRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData PaidDyadicSchmidtInput

-- The exact arbitrary suffix is preserved through the real source execution.
example {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1)))
 (z rho : Frac) (tail : Bits) (time space : ℕ)
 (hD:Runs D (RedundantGridTable.encode z) (natBits (N z)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail)
  ⟨none,default,finalTail z rho tail⟩ (budgetTail z rho tail time) :=
 source_exec_tail D z rho tail time space hD

example (z rho : Frac) (tail : Bits) : inputTail z rho tail =
 RedundantGridTable.encode z++(RedundantGridTable.encode rho++tail) := by
 simp only [inputTail,GaussianCodec.encode,List.append_assoc]
example (z rho : Frac) (tail : Bits) : outputTail z rho tail =
 natBits (N z)++(RedundantGridTable.encode rho++tail) := rfl
example (z rho : Frac) (tail : Bits) (time : ℕ) : budgetTail z rho tail time =
 GaussianPrefixInput.budget (z,rho) tail+20*(1+tail.length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode rho).reverse tail.reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode z).length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (N z)).reverse
  (RedundantGridTable.encode rho++tail).reverse+1 := rfl
example (z rho : Frac) (tail : Bits) :
 finalTail z rho tail outputSlot=(outputTail z rho tail).reverse := outputTail_only z rho tail
example (z rho : Frac) (tail : Bits) (k : Slot) (h:k≠outputSlot) : finalTail z rho tail k=[] :=
 outsideTail z rho tail k h

-- Both the empty and an arbitrary nonempty vector-shaped suffix are admitted;
-- noncanonical cancellation and signed denominators remain original bytes.
def cancelled : Frac := ⟨(7,7),(2,9),by decide⟩
def signed : Frac := ⟨(0,1),(0,2),by decide⟩
def vector : Vec | 0=>cancelled | 1=>signed | _=>ofNat 1
example : outputTail cancelled signed [] = natBits (N cancelled)++RedundantGridTable.encode signed := by
 simp only [outputTail,List.append_nil]
example : outputTail cancelled signed (VectorNormRadiusData.encode vector) =
 natBits (N cancelled)++(RedundantGridTable.encode signed++VectorNormRadiusData.encode vector) := rfl

-- A fixed genuine denominator machine supplies the child execution; no N or
-- correctness witness is supplied as a runtime input to the source.
example :
 ∃ (q : ℕ) (P : ClogCeilResources.Constants) (coef : ℕ)
 (D : TM0.Machine Symbol (Fin (q+1))), 0<coef ∧
 ∀ (z rho : Frac) (tail : Bits),
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail) ⟨none,default,finalTail z rho tail⟩
  (budgetTail z rho tail (coef*DyadicAccuracyResources.sizeBudget P (RedundantGridTable.encode z).length)) := by
 obtain ⟨q,P,coef,D,hcoef,hD⟩:=DyadicAccuracyResources.raw_denominator
 refine ⟨q,P,coef,D,hcoef,?_⟩
 intro z rho tail
 exact source_exec_tail D z rho tail _ _ (hD z)
end QuantumAlgorithmResearchTests.PaidDyadicTailRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilStepResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.ClogCeilStepResourcesRegression

-- Fixed machine before every original fraction and every state, including p=0.
-- No sign flag, affine output, natural-fraction word or child run is supplied.
example :
 ∃ (states : ℕ) (P : ClogCeilStepResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ),
 Runs M (RedundantGridTable.encode q++(natBits k++natBits p))
  (RedundantGridTable.encode q++
   (natBits (if (p:ℚ)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q then k+1 else k)++
    natBits (if (p:ℚ)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q then 2*p else p)))
  (coef*ClogCeilStepResources.sizeBudget P (RedundantGridTable.encode q++(natBits k++natBits p)).length)
  (coef*ClogCeilStepResources.sizeBudget P (RedundantGridTable.encode q++(natBits k++natBits p)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=ClogCeilStepResources.raw_step
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q k p
 have h:=hM q k p
 by_cases hg:(p:ℚ)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q <;>
  simpa [ClogCeilData.encode,ClogCeilData.step,ClogCeilData.guard,hg] using h

example (P : ClogCeilStepResources.Constants) {m n : ℕ} (hm:m ≤ n) :
 ClogCeilStepResources.sizeBudget P m ≤ ClogCeilStepResources.sizeBudget P n :=
 ClogCeilStepResources.sizeBudget_mono P hm

example (P : ClogCeilStepResources.Constants) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 PaidClogCeilStep.budget q k p
  (ClogCeilStepResources.incrementTime P (ClogCeilData.encode q (k,p)).length)
  (ClogCeilStepResources.doubleTime P (ClogCeilData.encode q (k,p)).length)
  (ClogCeilStepResources.fractionTime P (ClogCeilData.encode q (k,p)).length)
  (ClogCeilStepResources.compareTime P (ClogCeilData.encode q (k,p)).length) ≤
 ClogCeilStepResources.sourceSize P (ClogCeilData.encode q (k,p)).length :=
 ClogCeilStepResources.source_budget_bound P q k p

example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (0,1)=(0,1) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (0,1)=(1,2) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (10,4)=(10,4) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (7,0)=(8,0) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.step ⟨(5,5),(2,7),by decide⟩ (7,0)=(7,0) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : ClogCeilData.step ⟨(6,0),(0,2),by decide⟩ (7,0)=(7,0) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : ClogCeilData.step ⟨(1,0),(4,0),by decide⟩ (2,1)=(2,1) := by norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]

end QuantumAlgorithmResearchTests.ClogCeilStepResourcesRegression

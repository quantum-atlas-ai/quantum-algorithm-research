import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseFinish
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSchmidtPhaseFinishRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

-- All three original fraction codecs are the only input; the inverse,
-- both products and both subtractions are executed by the fixed program.
example (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSchmidtPhaseFinish.program
  (TM2.init PaidSchmidtPhaseFinish.inputSlot
   (RedundantGridTable.encode n++(RedundantGridTable.encode m++RedundantGridTable.encode d)).reverse)
  ⟨none,default,PaidSchmidtPhaseFinish.finalState n m d⟩
  (PaidSchmidtPhaseFinish.budget n m d) := by
 simpa only [PaidSchmidtPhaseFinish.initial,PaidSchmidtPhaseFinish.input,
  SchmidtPhaseData.finishInput,GaussianCodec.encode,List.append_assoc] using
  PaidSchmidtPhaseFinish.source_exec n m d

example (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtPhaseFinish.finalState n m d PaidSchmidtPhaseFinish.outputSlot =
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub d n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv d)))++
  RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul m (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv d))).reverse :=
 PaidSchmidtPhaseFinish.output_correct n m d

-- The first subtraction keeps the original copied denominator and numerator;
-- the second retains the emitted one and its actual product input.
example (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtPhaseFinish.finalState n m d (.bank .dc) = (RedundantGridTable.encode d).reverse ∧
 PaidSchmidtPhaseFinish.finalState n m d (.bank .n) = (RedundantGridTable.encode n).reverse ∧
 PaidSchmidtPhaseFinish.finalState n m d (.bank .literal) = (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).reverse ∧
 PaidSchmidtPhaseFinish.finalState n m d (.bank (.product false)) =
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub d n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv d))).reverse := ⟨rfl,rfl,rfl,rfl⟩

example (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtPhaseFinish.budget n m d ≤ PaidSchmidtPhaseFinish.sourceCoefficient*
  (1+(GaussianCodec.encode (n,m)++RedundantGridTable.encode d).length)^3 :=
 PaidSchmidtPhaseFinish.budget_cubic n m d

example (n m d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (GaussianCodec.encode (SchmidtPhaseData.finishResult n m d)).length ≤
 48*(GaussianCodec.encode (n,m)++RedundantGridTable.encode d).length+104 :=
 PaidSchmidtPhaseFinish.output_length n m d

-- Equal noncanonical numerator fields mean numeric zero even with a
-- negative stored denominator; neither N nor M must be zero in this test.
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
example : values (SchmidtPhaseData.finishResult (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) cancelled)=(1,0) := by
 rw [SchmidtPhaseData.finishResult_values]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]

def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3,0),(0,6),by decide⟩
example : values (SchmidtPhaseData.finishResult (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) negativeDen)=(-2,-4) := by
 rw [SchmidtPhaseData.finishResult_values]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat]

end QuantumAlgorithmResearchTests.PaidSchmidtPhaseFinishRegression

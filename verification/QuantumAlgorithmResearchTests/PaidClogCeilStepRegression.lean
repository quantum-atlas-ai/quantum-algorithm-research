import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilStep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidClogCeilStepRegression

-- Fixed child machines precede every runtime field. Copies, comparison input,
-- branch bit and candidate banks are produced inside this sole-input source.
example {qI qD qF qC : ℕ}
 (I : TM0.Machine Symbol (Fin (qI+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) (C : TM0.Machine Symbol (Fin (qC+1)))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p tI sI tD sD tF sF tC sC : ℕ)
 (hI:Runs I (natBits k) (natBits (k+1)) tI sI)
 (hD:Runs D (natBits p) (natBits (2*p)) tD sD)
 (hF:Runs F (natBits p) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat p)) tF sF)
 (hC:Runs C (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat p)++RedundantGridTable.encode q)
  [ClogCeilData.guard q (k,p)] tC sC) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidClogCeilStep.program I D F C)
  (TM2.init PaidClogCeilStep.rawSlot (ClogCeilData.encode q (k,p)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidClogCeilStep.outputSlot
   (ClogCeilData.encode q (ClogCeilData.step q (k,p))).reverse⟩
  (PaidClogCeilStep.budget q k p tI tD tF tC) :=
 PaidClogCeilStep.source_exec I D F C q k p tI sI tD sD tF sF tC sC hI hD hF hC

-- Cleanup is universal over all scratch banks, in either branch.
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) (j : PaidClogCeilStep.Slot)
 (h:j≠PaidClogCeilStep.outputSlot) : PaidClogCeilStep.finalState q k p j=[] := by
 simp [PaidClogCeilStep.finalState,h]

-- Equality retains the original fields; arbitrary zero powers are valid input.
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8) (3,8)=(3,8) := by
 norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : ClogCeilData.step (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (4,0)=(5,0) := by
 norm_num [ClogCeilData.step,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

end QuantumAlgorithmResearchTests.PaidClogCeilStepRegression

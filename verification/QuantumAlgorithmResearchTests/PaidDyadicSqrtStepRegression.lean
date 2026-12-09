import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtStep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtStepRegression

-- Three fixed children precede all runtime data. The sole source input is the
-- original six-field codec; no candidate, duplicate, flag or bank is supplied.
example {q20 q21 qG : ℕ}
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1)))
 (G : TM0.Machine Symbol (Fin (qG+1))) (c20 c21 : ℕ)
 (h20:∀ n,Runs M20 (natBits n) (natBits (2*n)) (c20*(1+(natBits n).length)^3) (c20*(1+(natBits n).length)^3))
 (h21:∀ n,Runs M21 (natBits n) (natBits (2*n+1)) (c21*(1+(natBits n).length)^3) (c21*(1+(natBits n).length)^3))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b t s : ℕ)
 (hG:Runs G (RedundantGridTable.encode q++(natBits (2*a+1)++natBits (2*b)))
  [DyadicSqrtGuardData.flag q (2*a+1) (2*b)] t s) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidDyadicSqrtStep.program M20 M21 G)
  (TM2.init PaidDyadicSqrtStep.rawSlot (RedundantGridTable.encode q++(natBits a++natBits b)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidDyadicSqrtStep.outputSlot
    (DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b))).reverse⟩
  (PaidDyadicSqrtStep.budget c20 c21 q a b t) := by
 rw [←PaidDyadicSqrtStep.output_eq_step q a b]
 exact PaidDyadicSqrtStep.source_exec M20 M21 G c20 c21 h20 h21 q a b t s hG

example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : PaidDyadicSqrtStep.output q a b=
 DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b)) := PaidDyadicSqrtStep.output_eq_step q a b

example (word : Bits) (j : PaidDyadicSqrtStep.Slot) (h:j≠PaidDyadicSqrtStep.outputSlot) :
 PaidDyadicSqrtStep.finalState word j=[] := by simp [PaidDyadicSqrtStep.finalState,h]

-- Strict guard false includes equality, so this tie selects the odd candidate.
example : PaidDyadicSqrtStep.output (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4)) 0 1=
 RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofRat (1/4))++(natBits 1++natBits 2) := by
 rw [PaidDyadicSqrtStep.output_eq_step]
 norm_num [DyadicSqrtData.encode,DyadicSqrtData.step,DyadicSqrtData.guard_spec,
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofRat]

example : PaidDyadicSqrtStep.output (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) 0 1=
 RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)++(natBits 0++natBits 2) := by
 rw [PaidDyadicSqrtStep.output_eq_step]
 rfl
end QuantumAlgorithmResearchTests.PaidDyadicSqrtStepRegression

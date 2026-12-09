import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAbsolute
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.PaidFractionAbsoluteRegression

-- One actual fixed machine, original four fields, no sign/word/run input.
example :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode x)
  (RedundantGridTable.encode (if RedundantOrder.negative x then Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x else x))
  (coef*PaidFractionAbsolute.sizeBudget C (RedundantGridTable.encode x).length)
  (coef*PaidFractionAbsolute.sizeBudget C (RedundantGridTable.encode x).length) :=
 PaidFractionAbsolute.raw_abs

-- The explicit retained sign coefficient also gives a closed degree-four fee.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode x)
  (RedundantGridTable.encode (VectorNormRadiusData.absFrac x))
  (coef*(1+(RedundantGridTable.encode x).length)^4)
  (coef*(1+(RedundantGridTable.encode x).length)^4) := by
 obtain ⟨states,C,coef,M,hC,hcoef,hM⟩:=PaidFractionAbsolute.raw_abs
 refine ⟨states,coef*(11023+10050*(1+C)^2),M,Nat.mul_pos hcoef (by positivity),?_⟩
 intro x
 have hb:=Nat.mul_le_mul_left coef (PaidFractionAbsolute.sizeBudget_four C (RedundantGridTable.encode x).length)
 have he : coef*(PaidFractionAbsolute.sizeBudget C (RedundantGridTable.encode x).length) ≤
  coef*(11023+10050*(1+C)^2)*(1+(RedundantGridTable.encode x).length)^4 := hb.trans_eq (by ring)
 exact runs_mono (hM x) he he

example (C : ℕ) {m n : ℕ} (h:m ≤ n) :
 PaidFractionAbsolute.sizeBudget C m ≤ PaidFractionAbsolute.sizeBudget C n :=
 PaidFractionAbsolute.sizeBudget_mono C h

-- The source endpoint explicitly clears every scratch bank and Local.
example {states : ℕ} (M : TM0.Machine Symbol (Fin (states+1))) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (time space : ℕ)
 (h : Runs M (RedundantGridTable.encode x) [RedundantOrder.negative x] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFractionAbsolute.program M)
  (TM2.init PaidFractionAbsolute.rawSlot (RedundantGridTable.encode x).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidFractionAbsolute.outputSlot
   (RedundantGridTable.encode (VectorNormRadiusData.absFrac x)).reverse⟩
  (PaidFractionAbsolute.budget x time) := PaidFractionAbsolute.source_exec M x time space h

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.absFrac x)=|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x| :=
 VectorNormRadiusData.absFrac_value x
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode (VectorNormRadiusData.absFrac x)).length=
 (RedundantGridTable.encode x).length := PaidFractionAbsolute.abs_length x

def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def positiveNegativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,6),(0,2),by decide⟩
example : VectorNormRadiusData.absFrac negativeDen=positiveNegativeDen := by decide
example : RedundantGridTable.encode (VectorNormRadiusData.absFrac negativeDen)=
 natBits 0++natBits 6++natBits 0++natBits 2 := by decide
example : VectorNormRadiusData.absFrac cancelled=cancelled := by decide
example : RedundantGridTable.encode (VectorNormRadiusData.absFrac cancelled)=
 natBits 5++natBits 5++natBits 2++natBits 7 := by decide
example : VectorNormRadiusData.absFrac positiveNegativeDen=positiveNegativeDen := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.absFrac negativeDen)=3 := by
 rw [VectorNormRadiusData.absFrac_value]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,negativeDen]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.absFrac cancelled)=0 := by
 rw [VectorNormRadiusData.absFrac_value]
 norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]

end QuantumAlgorithmResearchTests.PaidFractionAbsoluteRegression

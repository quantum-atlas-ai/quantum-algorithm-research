import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtGuard
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.PaidDyadicSqrtGuardRegression

-- One fixed machine before every original six-field codec; no banks or runs.
example :
 ∃ (states : ℕ) (P : PaidDyadicSqrtGuard.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (c d : ℕ),Runs M (RedundantGridTable.encode q++(natBits c++natBits d))
  [RedundantOrder.lt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul q (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (d*d))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (c*c))]
  (coef*PaidDyadicSqrtGuard.sizeBudget P (RedundantGridTable.encode q++(natBits c++natBits d)).length)
  (coef*PaidDyadicSqrtGuard.sizeBudget P (RedundantGridTable.encode q++(natBits c++natBits d)).length) :=
 PaidDyadicSqrtGuard.raw_guard

example (P : PaidDyadicSqrtGuard.Constants) {m n : ℕ} (hm : m ≤ n) :
 PaidDyadicSqrtGuard.sizeBudget P m ≤ PaidDyadicSqrtGuard.sizeBudget P n :=
 PaidDyadicSqrtGuard.sizeBudget_mono P hm

-- This is a consumer of the prepared candidate word; affine production is separate.
example :
 ∃ (states : ℕ) (P : PaidDyadicSqrtGuard.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),Runs M (RedundantGridTable.encode q++(natBits (2*a+1)++natBits (2*b)))
  [DyadicSqrtData.guard q (a,b)]
  (coef*PaidDyadicSqrtGuard.sizeBudget P (RedundantGridTable.encode q++(natBits (2*a+1)++natBits (2*b))).length)
  (coef*PaidDyadicSqrtGuard.sizeBudget P (RedundantGridTable.encode q++(natBits (2*a+1)++natBits (2*b))).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=PaidDyadicSqrtGuard.raw_guard
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q a b
 simpa only [DyadicSqrtGuardData.input,DyadicSqrtGuardData.flag_eq_guard] using hM q (2*a+1) (2*b)

example : DyadicSqrtGuardData.flag (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) 1 1=false := by decide
example : DyadicSqrtGuardData.flag (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-1)) 1 1=true := by decide
example : DyadicSqrtGuardData.flag ⟨(3,3),(0,2),by decide⟩ 0 0=false := by decide
example : DyadicSqrtGuardData.flag ⟨(1,0),(4,0),by decide⟩ 1 2=false := by decide

end QuantumAlgorithmResearchTests.PaidDyadicSqrtGuardRegression

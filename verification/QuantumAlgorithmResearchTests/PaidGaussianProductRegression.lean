import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProduct
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProductRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Two original eight-field words are the sole input of one fixed program.
-- These are component banks of the exact original arithmetic, not host slices.
example (z w : RedundantCayley.Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidGaussianProduct.program
  (TM2.init PaidGaussianProduct.inputSlot (GaussianCodec.encode z++GaussianCodec.encode w).reverse)
  ⟨none,default,PaidGaussianProduct.finalState z w⟩ (PaidGaussianProduct.budget z w) :=
 PaidGaussianProduct.source_exec z w

example (z w : RedundantCayley.Gaussian) :
 PaidGaussianProduct.finalState z w PaidGaussianProduct.realSlot=
 (RedundantGridTable.encode (sub (mul z.1 w.1) (mul z.2 w.2))).reverse :=
 PaidGaussianProduct.real_output z w

example (z w : RedundantCayley.Gaussian) :
 PaidGaussianProduct.finalState z w PaidGaussianProduct.imagSlot=
 (RedundantGridTable.encode (add (mul z.1 w.2) (mul z.2 w.1))).reverse :=
 PaidGaussianProduct.imag_output z w

example : PaidGaussianProduct.realSlot≠PaidGaussianProduct.imagSlot := PaidGaussianProduct.real_ne_imag
example : PaidGaussianProduct.inputSlot≠PaidGaussianProduct.realSlot := PaidGaussianProduct.input_ne_real
example : PaidGaussianProduct.inputSlot≠PaidGaussianProduct.imagSlot := PaidGaussianProduct.input_ne_imag

example {b : ℕ} {z w : RedundantCayley.Gaussian} (hz:RedundantCayley.PairBound b z) (hw:RedundantCayley.PairBound b w) :
 PaidGaussianProduct.budget z w≤10000000000000000*(1+b)^3 :=
 (PaidGaussianProduct.budget_bound hz hw).trans (PaidGaussianProduct.inputBudget_cubic b)

-- The negative real result keeps the actual redundant numerator (3,8).
example : (SchmidtWedgeData.product (ofNat 1,ofNat 2) (ofNat 3,ofNat 4)).1=
 (⟨(3,8),(1,0),by decide⟩:Frac) := by decide
example : (SchmidtWedgeData.product (ofNat 1,ofNat 2) (ofNat 3,ofNat 4)).2=ofNat 10 := by decide

def cancelled : Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Frac := ⟨(6,0),(0,2),by decide⟩
example :
 PaidGaussianProduct.finalState (cancelled,negativeDen) (ofNat 0,ofNat 1) PaidGaussianProduct.realSlot=
 (RedundantGridTable.encode (sub (mul cancelled (ofNat 0)) (mul negativeDen (ofNat 1)))).reverse :=
 PaidGaussianProduct.real_output _ _

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProductRegression

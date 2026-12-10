import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

example (z plus minus : RedundantCayley.Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidCandidateMatrixProducts.program
  (PaidCandidateMatrixProducts.initial z plus minus)
  ⟨none,default,PaidCandidateMatrixProducts.finalState z plus minus⟩
  (PaidCandidateMatrixProducts.budget z plus minus) :=
 PaidCandidateMatrixProducts.source_exec z plus minus

example (z plus minus : RedundantCayley.Gaussian) :
 (PaidCandidateMatrixProducts.initial z plus minus).stk =
 Function.update (Function.update (Function.update (fun _ => [])
  (PaidCandidateMatrixProducts.inputSlot 0) (GaussianCodec.encode z).reverse)
  (PaidCandidateMatrixProducts.inputSlot 1) (GaussianCodec.encode plus).reverse)
  (PaidCandidateMatrixProducts.inputSlot 2) (GaussianCodec.encode minus).reverse :=
 PaidCandidateMatrixProducts.initial_state z plus minus

example (z plus minus : RedundantCayley.Gaussian) :
 PaidCandidateMatrixProducts.finalState z plus minus (PaidCandidateMatrixProducts.outputSlot 0) =
  (RedundantGridTable.encode (mul z.1 plus.1)).reverse :=
 PaidCandidateMatrixProducts.output z plus minus 0
example (z plus minus : RedundantCayley.Gaussian) :
 PaidCandidateMatrixProducts.finalState z plus minus (PaidCandidateMatrixProducts.outputSlot 1) =
  (RedundantGridTable.encode (mul z.1 plus.2)).reverse :=
 PaidCandidateMatrixProducts.output z plus minus 1
example (z plus minus : RedundantCayley.Gaussian) :
 PaidCandidateMatrixProducts.finalState z plus minus (PaidCandidateMatrixProducts.outputSlot 2) =
  (RedundantGridTable.encode (mul z.2 minus.1)).reverse :=
 PaidCandidateMatrixProducts.output z plus minus 2
example (z plus minus : RedundantCayley.Gaussian) :
 PaidCandidateMatrixProducts.finalState z plus minus (PaidCandidateMatrixProducts.outputSlot 3) =
  (RedundantGridTable.encode (mul z.2 minus.2)).reverse :=
 PaidCandidateMatrixProducts.output z plus minus 3

example {b : ℕ} {z plus minus : RedundantCayley.Gaussian}
 (hz : RedundantCayley.PairBound b z) (hp : RedundantCayley.PairBound b plus)
 (hm : RedundantCayley.PairBound b minus) :
 PaidCandidateMatrixProducts.budget z plus minus ≤ PaidCandidateMatrixProducts.sizeBudget b :=
 PaidCandidateMatrixProducts.budget_bound hz hp hm
example (b : ℕ) :
 PaidCandidateMatrixProducts.sizeBudget b ≤ 10000000000000*(1+b)^3 :=
 PaidCandidateMatrixProducts.sizeBudget_cubic b

example (z plus minus : RedundantCayley.Gaussian) :
 PaidCandidateMatrixProducts.finalState z plus minus = fun k => match k with
 | .multiply i .output =>
   (RedundantGridTable.encode (CandidateMatrixData.part z plus minus i)).reverse
 | _ => [] := PaidCandidateMatrixProducts.finalState_clean z plus minus

-- Redundant zero fields survive the original products without normalization.
private def redundantZero : Frac := sub (ofNat 1) (ofNat 1)
private def z : RedundantCayley.Gaussian := (redundantZero,ofNat 2)
private def plus : RedundantCayley.Gaussian := (ofNat 3,ofNat 4)
private def minus : RedundantCayley.Gaussian := (ofNat 5,ofNat 6)
example : (CandidateMatrixData.part z plus minus 0).num = (3,3) := rfl
example : (CandidateMatrixData.part z plus minus 1).num = (4,4) := rfl
example : (CandidateMatrixData.part z plus minus 2).num = (10,0) := rfl
example : (CandidateMatrixData.part z plus minus 3).num = (12,0) := rfl

example (a b : Fin 3) (h : a ≠ b) :
 PaidCandidateMatrixProducts.inputSlot a ≠ PaidCandidateMatrixProducts.inputSlot b := by
 intro he
 exact h (PaidCandidateMatrixProducts.Slot.parse.inj he).1
example (a b : Fin 4) (h : a ≠ b) :
 PaidCandidateMatrixProducts.outputSlot a ≠ PaidCandidateMatrixProducts.outputSlot b := by
 intro he
 exact h (PaidCandidateMatrixProducts.Slot.multiply.inj he).1

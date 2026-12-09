import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumn
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
set_option warningAsError true
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumnRegression

-- The sole row-major matrix word is parsed in full; the output takes entries
-- 00 and 10, not the first half (00 and 01) of that original word.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ A : MatrixCodec.Matrix,Runs M (MatrixCodec.encode A)
  (GaussianCodec.encode (A 0 0)++GaussianCodec.encode (A 1 0))
  (coef*(1+(MatrixCodec.encode A).length)^2) (coef*(1+(MatrixCodec.encode A).length)^2) :=
 PaidMatrixFirstColumn.raw_column

example (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMatrixFirstColumn.program
  (TM2.init PaidMatrixFirstColumn.rawSlot (MatrixCodec.encode A).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidMatrixFirstColumn.outputSlot
   (GaussianCodec.encode (A 0 0)++GaussianCodec.encode (A 1 0)).reverse⟩
  (51000*(1+(MatrixCodec.encode A).length)^2) := PaidMatrixFirstColumn.source_exec A

example (A : MatrixCodec.Matrix) (k : PaidMatrixFirstColumn.Slot) (hk:k≠PaidMatrixFirstColumn.outputSlot) :
 PaidMatrixFirstColumn.finalState A k=[] := PaidMatrixFirstColumn.outside A k hk

def sample : MatrixCodec.Matrix := fun i j=>
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (1+4*i.val+2*j.val),Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2+4*i.val+2*j.val))

example : SchmidtSpinorData.columnWord sample=
 GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)++
 GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 6) := rfl

example : SchmidtSpinorData.columnWord sample≠
 GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)++
 GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4) := by decide

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumnRegression

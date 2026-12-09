import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtWedge
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidSchmidtWedgeRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSchmidtWedge.program (PaidSchmidtWedge.initial A)
 ⟨none,default,PaidSchmidtWedge.finalState A⟩ (PaidSchmidtWedge.budget A) :=
 PaidSchmidtWedge.source_exec A

example (A : MatrixCodec.Matrix) :
 PaidSchmidtWedge.finalState A PaidSchmidtWedge.outputSlot =
 (GaussianCodec.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (SchmidtWedgeData.product (A 0 0) (A 1 1)).1
   (SchmidtWedgeData.product (A 0 1) (A 1 0)).1,
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (SchmidtWedgeData.product (A 0 0) (A 1 1)).2
   (SchmidtWedgeData.product (A 0 1) (A 1 0)).2)).reverse :=
 PaidSchmidtWedge.output_correct A

example (A : MatrixCodec.Matrix) :
 PaidSchmidtWedge.budget A ≤ 100000000000000000000*(1+(MatrixCodec.encode A).length)^3 :=
 PaidSchmidtWedge.budget_cubic A

example (A : MatrixCodec.Matrix) :
 PaidSchmidtWedge.input A = GaussianCodec.encode (A 0 0)++
 (GaussianCodec.encode (A 0 1)++(GaussianCodec.encode (A 1 0)++GaussianCodec.encode (A 1 1))) := rfl

-- The source deliberately retains arithmetic workspaces; paid raw cleanup is separate.
example (A : MatrixCodec.Matrix) : PaidSchmidtWedge.finalState A =
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame PaidSchmidtWedge.joinCode (PaidSchmidtWedge.afterSub1 A)
 (PaidFractionMultiplicationAdditionHandoff.state [] [] [] []
   (SchmidtWedgeData.matrixOutput A).reverse) := rfl
end QuantumAlgorithmResearchTests.PaidSchmidtWedgeRegression

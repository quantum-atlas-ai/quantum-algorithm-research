import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtMatrixAssembly
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSchmidtMatrixAssemblyRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The actual source starts with the phase and root on a single physical word;
-- no inverse, quotient, part bank or subroutine execution is supplied.
example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSchmidtMatrixAssembly.program (PaidSchmidtMatrixAssembly.initial z s)
  ⟨none,default,PaidSchmidtMatrixAssembly.finalState z s⟩ (PaidSchmidtMatrixAssembly.budget z s) :=
 PaidSchmidtMatrixAssembly.source_exec z s

example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtMatrixAssembly.input z s=GaussianCodec.encode z++RedundantGridTable.encode s := rfl

example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtMatrixAssembly.finalState z s PaidSchmidtMatrixAssembly.outputSlot =
 (MatrixCodec.encode (SchmidtMatrixData.matrix z s)).reverse :=
 PaidSchmidtMatrixAssembly.output_correct z s

example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtMatrixAssembly.budget z s ≤ PaidSchmidtMatrixAssembly.sourceCoefficient*
  (1+(GaussianCodec.encode z++RedundantGridTable.encode s).length)^3 :=
 PaidSchmidtMatrixAssembly.budget_cubic z s

-- The four input banks to the existing assembly are the physical parts;
-- residual compiler, not this source, is responsible for clearing them.
example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtMatrixAssembly.finalState z s (.bank (.part 0)) =
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 7) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv s))).reverse := by rfl
example (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidSchmidtMatrixAssembly.finalState z s (.bank (.part 2)) =
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv s)))).reverse := by rfl

end QuantumAlgorithmResearchTests.PaidSchmidtMatrixAssemblyRegression

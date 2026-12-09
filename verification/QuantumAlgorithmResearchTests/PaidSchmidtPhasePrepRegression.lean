import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhasePrep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSchmidtPhasePrepRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

-- The actual Gaussian square retains both squared components in physical
-- banks even after its real/imaginary output has been joined.
example (z : Gaussian) :
 PaidGaussianSquareSource.finalState z (PaidGaussianSquareSource.squareKey false)=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.1)).reverse := PaidSchmidtPhasePrep.square_bank z false
example (z : Gaussian) :
 PaidGaussianSquareSource.finalState z (PaidGaussianSquareSource.squareKey true)=
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 z.2)).reverse := PaidSchmidtPhasePrep.square_bank z true

-- One source starts on the original codec and produces the exact three
-- original arithmetic fractions. Its arithmetic residues are kept for cleanup.
example (z : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSchmidtPhasePrep.program (PaidSchmidtPhasePrep.initial z)
  ⟨none,default,PaidSchmidtPhasePrep.finalState z⟩ (PaidSchmidtPhasePrep.budget z) :=
 PaidSchmidtPhasePrep.source_exec z
example (z : Gaussian) : PaidSchmidtPhasePrep.finalState z PaidSchmidtPhasePrep.outputSlot =
 (GaussianCodec.encode (square z)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 z.2))).reverse :=
 PaidSchmidtPhasePrep.output_correct z
example (z : Gaussian) : PaidSchmidtPhasePrep.budget z ≤
 10100000000000000*(1+(GaussianCodec.encode z).length)^3 := PaidSchmidtPhasePrep.budget_cubic z
end QuantumAlgorithmResearchTests.PaidSchmidtPhasePrepRegression

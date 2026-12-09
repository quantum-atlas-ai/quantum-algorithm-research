import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrix
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidFrameMatrixRegression

-- This auxiliary source theorem composes the execution of the very fixed
-- quotient program with actual assembly. Its honest residue remains explicit.
example {qC qS qV : ℕ}
 (C : TM0.Machine Symbol (Fin (qC+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (V : TM0.Machine Symbol (Fin (qV+1))) (j : ℕ) (y : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (B : ℕ)
 (hQ:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFrameQuotients.program C S V)
  (TM2.init PaidFrameQuotients.rawSlot (natBits j++VectorNormRadiusData.encode y).reverse)
  ⟨none,default,PaidFrameQuotients.finalState j y⟩ B) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidFrameMatrix.program C S V)
  (TM2.init PaidFrameMatrix.rawSlot (natBits j++VectorNormRadiusData.encode y).reverse)
  ⟨none,default,PaidFrameMatrix.finalState j y⟩
  (B+PaidFrameMatrixAssembly.budget (FrameMatrixData.r0 j y) (FrameMatrixData.r1 j y)
   (FrameMatrixData.major j y) (FrameMatrixData.south y)+1) :=
 PaidFrameMatrix.source_exec C S V j y B hQ

example (j : ℕ) (y : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidFrameMatrix.finalState j y PaidFrameMatrix.outputSlot=
  (CandidateMatrixData.encodeParts (FrameMatrixData.frameParts j y)).reverse := PaidFrameMatrix.output j y

end QuantumAlgorithmResearchTests.PaidFrameMatrixRegression

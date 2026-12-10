import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.FrameMatrixResourcesRegression

-- Unlike the auxiliary source, the final raw theorem has no run, branch,
-- quotient, prepared part or cleanup premise. One machine precedes all data.
example : ∃ (states : ℕ) (P : FrameMatrixResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (y : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode (y 0)++
  (RedundantGridTable.encode (y 1)++RedundantGridTable.encode (y 2))))
  (CandidateMatrixData.encodeParts (FrameMatrixData.parts (FrameMatrixData.r0 j y)
   (FrameMatrixData.r1 j y) (FrameMatrixData.major j y) (RedundantOrder.negative (y 2))))
  (coef*FrameMatrixResources.sizeBudget P (natBits j++VectorNormRadiusData.encode y).length j)
  (coef*FrameMatrixResources.sizeBudget P (natBits j++VectorNormRadiusData.encode y).length j) :=
 FrameMatrixResources.raw_frame

example (P : FrameMatrixResources.Constants) {m n i j : ℕ} (hm:m≤n) (hi:i≤j) :
 FrameMatrixResources.sizeBudget P m i ≤ FrameMatrixResources.sizeBudget P n j :=
 FrameMatrixResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.FrameMatrixResourcesRegression

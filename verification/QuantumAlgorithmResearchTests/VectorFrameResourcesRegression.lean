import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorFrameResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.VectorFrameResourcesRegression

-- Original coordinates enter the same fixed machine that writes all 32
-- natural fields. Every interpreted entry equals the original executed frame.
example : ∃ (states : ℕ) (P : VectorFrameResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode (x 0)++
  (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))))
  (FrameMatrixData.encode j (DirectionChartData.direction x j))
  (coef*VectorFrameResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j)
  (coef*VectorFrameResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j) ∧
 ∀u v:Fin 2,RedundantCayley.values
  (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) u v)=
  RationalFrameCoordinates.frameData (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j u v :=
 VectorFrameResources.raw_certified

example (P : VectorFrameResources.Constants) {m n i j : ℕ} (hm:m≤n) (hi:i≤j) :
 VectorFrameResources.sizeBudget P m i ≤ VectorFrameResources.sizeBudget P n j :=
 VectorFrameResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.VectorFrameResourcesRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorChartUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.VectorChartUpperResourcesRegression

-- A single fixed machine precedes every count and all twelve original fields.
-- Original Frame values and accuracy concern its exact output bytes.
example : ∃ (states : ℕ) (P : VectorChartUpperResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode (x 0)++
  (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))))
  (RedundantGridTable.encode (VectorChartUpperResources.endpoint x j))
  (coef*VectorChartUpperResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j)
  (coef*VectorChartUpperResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorChartUpperResources.endpoint x j)=
  RationalFrameCoordinates.chartUpper (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorChartUpperResources.endpoint x j) ∧
 0≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorChartUpperResources.endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorChartUpperResources.endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j:ℝ) ≤ 2/(2:ℝ)^j :=
 VectorChartUpperResources.raw_accurate_upper

example (P : VectorChartUpperResources.Constants) {m n i j : ℕ} (hm:m≤n) (hi:i≤j) :
 VectorChartUpperResources.sizeBudget P m i ≤ VectorChartUpperResources.sizeBudget P n j :=
 VectorChartUpperResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.VectorChartUpperResourcesRegression

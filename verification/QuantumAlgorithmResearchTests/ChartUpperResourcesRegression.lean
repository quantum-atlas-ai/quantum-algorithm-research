import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ChartUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.ChartUpperResourcesRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open DirectionChartData
example : ∃ (states : ℕ) (P : ChartUpperResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (y : VectorNormRadiusData.Vec), Runs M (natBits j++VectorNormRadiusData.encode y)
  (RedundantGridTable.encode (ScaledDyadicSqrtData.endpoint
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (VectorNormRadiusData.absFrac (y 2))))
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) j))
  (coef*ChartUpperResources.sizeBudget P (input j y).length j)
  (coef*ChartUpperResources.sizeBudget P (input j y).length j) := ChartUpperResources.raw_upper
example (P : ChartUpperResources.Constants) {m n i j : ℕ} (hn:m≤n) (hj:i≤j) :
 ChartUpperResources.sizeBudget P m i≤ChartUpperResources.sizeBudget P n j :=
 ChartUpperResources.sizeBudget_mono P hn hj
example (x : VectorNormRadiusData.Vec) (j : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint (direction x j) j)=
 RationalFrameCoordinates.chartUpper (VectorNormRadiusData.values x)
  (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j := original_chart_value x j
end QuantumAlgorithmResearchTests.ChartUpperResourcesRegression

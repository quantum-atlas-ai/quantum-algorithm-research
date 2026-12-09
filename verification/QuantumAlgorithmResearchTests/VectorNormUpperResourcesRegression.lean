import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.VectorNormUpperResourcesRegression

-- One fixed actual machine precedes all original twelve fields and runtime
-- counts. Its output is certified against the original executed upperNorm.
example : ∃ (states : ℕ) (P : VectorNormUpperResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode (x 0)++
   (RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))))
  (RedundantGridTable.encode (VectorNormUpperResources.endpoint x j))
  (coef*VectorNormUpperResources.sizeBudget P
   (natBits j++VectorNormRadiusData.encode x).length j)
  (coef*VectorNormUpperResources.sizeBudget P
   (natBits j++VectorNormRadiusData.encode x).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormUpperResources.endpoint x j)=
  RationalDirectionIntervals.upperNorm (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormUpperResources.endpoint x j) ∧
 0≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormUpperResources.endpoint x j):ℝ)-
  Real.sqrt (RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x):ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormUpperResources.endpoint x j):ℝ)-
  Real.sqrt (RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x):ℝ) ≤
  (RationalFrameCoordinates.radius (VectorNormRadiusData.values x):ℝ)/(2:ℝ)^j :=
 VectorNormUpperResources.raw_accurate_upper

-- Count monotonicity concerns numerical count as well as stored-field width.
example (P : VectorNormUpperResources.Constants) {m n i j : ℕ}
 (hm:m≤n) (hi:i≤j) :
 VectorNormUpperResources.sizeBudget P m i ≤ VectorNormUpperResources.sizeBudget P n j :=
 VectorNormUpperResources.sizeBudget_mono P hm hi

end QuantumAlgorithmResearchTests.VectorNormUpperResourcesRegression

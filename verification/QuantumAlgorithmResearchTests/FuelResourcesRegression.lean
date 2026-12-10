import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.FuelResourcesRegression

-- Every intermediate value and count is produced from the original input.
-- Machines and pure natural constants precede all three stored fractions.
example :
 ∃ (states : ℕ) (P : FuelResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho radius delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (RedundantGridTable.encode rho++
  (RedundantGridTable.encode radius++RedundantGridTable.encode delta))
  (natBits (RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value radius) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)))
  (coef*FuelResources.sizeBudget P (RedundantGridTable.encode rho++
   (RedundantGridTable.encode radius++RedundantGridTable.encode delta)).length)
  (coef*FuelResources.sizeBudget P (RedundantGridTable.encode rho++
   (RedundantGridTable.encode radius++RedundantGridTable.encode delta)).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=FuelResources.raw_fuel
 exact ⟨states,P,coef,M,hcoef,fun rho radius delta=>hM ![rho,radius,delta]⟩

example (P : FuelResources.Constants) {m n : ℕ} (h:m ≤ n) :
 FuelResources.sizeBudget P m ≤ FuelResources.sizeBudget P n :=
 FuelResources.sizeBudget_mono P h

-- The exact original fuel, rather than an arbitrary larger sufficient count,
-- is the theorem's output also at total-division boundary cases.
example : RationalFrameCoordinates.fuel 1 1 1=4 := by
 norm_num [RationalFrameCoordinates.fuel]
example : RationalFrameCoordinates.fuel 0 1 1=3 := by
 norm_num [RationalFrameCoordinates.fuel]
example : RationalFrameCoordinates.fuel 1 1 0=0 := by
 norm_num [RationalFrameCoordinates.fuel]

end QuantumAlgorithmResearchTests.FuelResourcesRegression

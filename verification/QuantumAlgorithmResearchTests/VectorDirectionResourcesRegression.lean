import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorDirectionResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.VectorDirectionResourcesRegression

-- Same fixed machine before every original count and all twelve vector fields.
-- The denominator is the actual upper-norm representative, not an input bank.
example :
 ∃ (states : ℕ) (P : VectorDirectionResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (natBits j++(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))))
  (natBits j++(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 0) (VectorNormUpperResources.endpoint x j))++
   (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 1) (VectorNormUpperResources.endpoint x j))++
    RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 2) (VectorNormUpperResources.endpoint x j)))))
  (coef*VectorDirectionResources.sizeBudget P
   (natBits j++(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).length j)
  (coef*VectorDirectionResources.sizeBudget P
   (natBits j++(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))).length j) :=
 VectorDirectionResources.raw_direction

-- Same emitted words simultaneously carry the original scaled-value/range/sign facts.
example :
 ∃ (states : ℕ) (P : VectorDirectionResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : VectorNormRadiusData.Vec),
 Runs M (natBits j++VectorNormRadiusData.encode x) (DirectionChartData.directionOutput j x)
  (coef*VectorDirectionResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j)
  (coef*VectorDirectionResources.sizeBudget P (natBits j++VectorNormRadiusData.encode x).length j) ∧
 ∀ i : Fin 3,
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction x j i)=
  RationalFrameCoordinates.scaled (VectorNormRadiusData.values x)
   (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) j i ∧
 |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction x j i)| ≤ 1 ∧
 RedundantOrder.negative (DirectionChartData.direction x j i)=RedundantOrder.negative (x i) :=
 VectorDirectionResources.raw_certified

example (P : VectorDirectionResources.Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 VectorDirectionResources.sizeBudget P m i ≤ VectorDirectionResources.sizeBudget P n j :=
 VectorDirectionResources.sizeBudget_mono P hm hi

example (P : VectorDirectionResources.Constants) (j : ℕ) (x : VectorNormRadiusData.Vec) :
 PaidVectorDirection.budget j x (VectorDirectionResources.upperTime P (DirectionChartData.input j x).length j)
  (fun _=>VectorDirectionResources.divisionTime P (DirectionChartData.input j x).length j) ≤
 VectorDirectionResources.sourceSize P (DirectionChartData.input j x).length j :=
 VectorDirectionResources.source_budget_bound P j x

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : VectorNormRadiusData.Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4

-- Arbitrary precision, including zero, uses the same actual producer.
example :
 ∃ (states : ℕ) (P : VectorDirectionResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ j : ℕ,Runs M (natBits j++VectorNormRadiusData.encode sample) (DirectionChartData.directionOutput j sample)
  (coef*VectorDirectionResources.sizeBudget P (natBits j++VectorNormRadiusData.encode sample).length j)
  (coef*VectorDirectionResources.sizeBudget P (natBits j++VectorNormRadiusData.encode sample).length j) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=VectorDirectionResources.raw_direction
 exact ⟨states,P,coef,M,hcoef,fun j=>hM j sample⟩

example (j : ℕ) : RedundantOrder.negative (DirectionChartData.direction sample j 0)=false := by
 rw [DirectionChartData.direction_sign]
 decide
example (j : ℕ) : RedundantOrder.negative (DirectionChartData.direction sample j 1)=true := by
 rw [DirectionChartData.direction_sign]
 decide
example : |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction sample 0 2)| ≤ 1 :=
 DirectionChartData.direction_abs_le_one sample 0 2

end QuantumAlgorithmResearchTests.VectorDirectionResourcesRegression

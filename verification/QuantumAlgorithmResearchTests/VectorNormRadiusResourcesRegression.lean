import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.VectorNormRadiusResourcesRegression

-- Same fixed machine before all twelve original fields, with exact redundant
-- arithmetic in both emitted fraction codecs, rather than free normalized data.
example :
 ∃ (states : ℕ) (P : VectorNormRadiusResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (x 0) (x 0)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (x 1) (x 1)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (x 2) (x 2))))++
   RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (VectorNormRadiusData.absFrac (x 0))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (VectorNormRadiusData.absFrac (x 1)) (VectorNormRadiusData.absFrac (x 2))))))
  (coef*VectorNormRadiusResources.sizeBudget P
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length)
  (coef*VectorNormRadiusResources.sizeBudget P
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length) :=
 VectorNormRadiusResources.raw_output

-- All semantic claims concern those same representatives and the same run.
example :
 ∃ (states : ℕ) (P : VectorNormRadiusResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
 Runs M (VectorNormRadiusData.encode x)
  (RedundantGridTable.encode (VectorNormRadiusData.norm x)++RedundantGridTable.encode (VectorNormRadiusData.radius x))
  (coef*VectorNormRadiusResources.sizeBudget P (VectorNormRadiusData.encode x).length)
  (coef*VectorNormRadiusResources.sizeBudget P (VectorNormRadiusData.encode x).length) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.norm x)=RationalDirectionIntervals.rationalNormSq (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.radius x)=RationalFrameCoordinates.radius (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.radius x) ∧ 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.norm x) ∧
 value (VectorNormRadiusData.norm x) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.radius x)^2 :=
 VectorNormRadiusResources.raw_certified

example (P : VectorNormRadiusResources.Constants) {m n : ℕ} (hm:m ≤ n) :
 VectorNormRadiusResources.sizeBudget P m ≤ VectorNormRadiusResources.sizeBudget P n :=
 VectorNormRadiusResources.sizeBudget_mono P hm
example (P : VectorNormRadiusResources.Constants) (x : VectorNormRadiusData.Vec) :
 PaidVectorNormRadius.budget x
  (fun _=>VectorNormRadiusResources.squareTime P (VectorNormRadiusData.encode x).length)
  (fun _=>VectorNormRadiusResources.absTime P (VectorNormRadiusData.encode x).length)
  (fun _=>VectorNormRadiusResources.addTime P (VectorNormRadiusData.encode x).length) ≤
 VectorNormRadiusResources.sourceSize P (VectorNormRadiusData.encode x).length :=
 VectorNormRadiusResources.source_budget_bound P x

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(0,2),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(9,1),(0,2),by decide⟩
def boundaryVector : VectorNormRadiusData.Vec := ![cancelled,negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0]
example :
 ∃ (states : ℕ) (P : VectorNormRadiusResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 Runs M (VectorNormRadiusData.encode boundaryVector) (VectorNormRadiusData.output boundaryVector)
  (coef*VectorNormRadiusResources.sizeBudget P (VectorNormRadiusData.encode boundaryVector).length)
  (coef*VectorNormRadiusResources.sizeBudget P (VectorNormRadiusData.encode boundaryVector).length) ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (VectorNormRadiusData.radius boundaryVector) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=VectorNormRadiusResources.raw_certified
 exact ⟨states,P,coef,M,hcoef,(hM boundaryVector).1,(hM boundaryVector).2.2.2.1⟩

end QuantumAlgorithmResearchTests.VectorNormRadiusResourcesRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.FuelRatioResourcesRegression

-- One actual fixed machine, only the twelve original natural fields.
-- The nested expression preserves the exact original division/addition/product order.
example :
 ∃ (states : ℕ) (P : FuelRatioResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : VectorNormRadiusData.Vec,
 Runs M (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)))
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x 1) (x 0)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))) (x 2)))
  (coef*FuelRatioResources.sizeBudget P
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length)
  (coef*FuelRatioResources.sizeBudget P
   (RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length) :=
 FuelRatioResources.raw_ratio

-- Value equality belongs to the same actual output, including zero division.
example :
 ∃ (states : ℕ) (P : FuelRatioResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x : VectorNormRadiusData.Vec,Runs M (FuelRatioData.encode x) (RedundantGridTable.encode (FuelRatioData.ratio x))
  (coef*FuelRatioResources.sizeBudget P (FuelRatioData.encode x).length)
  (coef*FuelRatioResources.sizeBudget P (FuelRatioData.encode x).length) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (FuelRatioData.ratio x)=
  8*(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 1)/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 0)+1)/Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2) :=
 FuelRatioResources.raw_certified

example (P : FuelRatioResources.Constants) {m n : ℕ} (hm:m ≤ n) :
 FuelRatioResources.sizeBudget P m ≤ FuelRatioResources.sizeBudget P n :=
 FuelRatioResources.sizeBudget_mono P hm

example (P : FuelRatioResources.Constants) (x : VectorNormRadiusData.Vec) :
 PaidFuelRatio.budget x (FuelRatioResources.divisionTime P (FuelRatioData.encode x).length)
  (FuelRatioResources.additionTime P (FuelRatioData.encode x).length)
  (FuelRatioResources.productTime P (FuelRatioData.encode x).length) ≤
 FuelRatioResources.sourceSize P (FuelRatioData.encode x).length := FuelRatioResources.source_budget_bound P x

-- This bridge identifies the later clog consumer's target; it is not itself
-- an assertion that this ratio machine already emits the natural fuel word.
example (x : VectorNormRadiusData.Vec) :
 ClogCeilData.target (FuelRatioData.ratio x)=RationalFrameCoordinates.fuel
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 0)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 1)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2)) :=
 FuelRatioData.target_eq_fuel x

def rhoZero : VectorNormRadiusData.Vec | 0=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3 | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2
def deltaZero : VectorNormRadiusData.Vec | 0=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2 | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3 | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def cancelledInput : VectorNormRadiusData.Vec | 0=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2 | 1=>cancelled | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(1,0),(0,2),by decide⟩
def signedInput : VectorNormRadiusData.Vec | 0=>negativeDen | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2 | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1

example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (FuelRatioData.ratio rhoZero)=4 := by
 rw [FuelRatioData.ratio_value]
 norm_num [rhoZero,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (FuelRatioData.ratio deltaZero)=0 := by
 rw [FuelRatioData.ratio_value]
 norm_num [deltaZero,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (FuelRatioData.ratio cancelledInput)=4 := by
 rw [FuelRatioData.ratio_value]
 have hc:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value cancelled=0:=by norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 norm_num [cancelledInput,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,hc]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (FuelRatioData.ratio signedInput)= -24 := by
 rw [FuelRatioData.ratio_value]
 have hn:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value negativeDen= -(1:ℚ)/2:=by norm_num [negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 norm_num [signedInput,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,hn]

end QuantumAlgorithmResearchTests.FuelRatioResourcesRegression

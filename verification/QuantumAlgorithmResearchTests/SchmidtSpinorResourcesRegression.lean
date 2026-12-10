import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtSpinorResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Fixed machines precede every original fraction. No precomputed epsilon,
-- frame, spinor, norm certificate or child execution is an input.
example :
 ∃ (states : ℕ) (P : SchmidtSpinorResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec),
 Runs M (GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
  ((GaussianCodec.encode (SchmidtSpinorData.frameMatrix rho delta x 0 0)++
    GaussianCodec.encode (SchmidtSpinorData.frameMatrix rho delta x 1 0))++
   (GaussianCodec.encode (SchmidtSpinorData.frameMatrix rho delta y 0 0)++
    GaussianCodec.encode (SchmidtSpinorData.frameMatrix rho delta y 1 0)))
  (coef*SchmidtSpinorResources.sizeBudget P (SchmidtSpinorData.input rho delta x y).length)
  (coef*SchmidtSpinorResources.sizeBudget P (SchmidtSpinorData.input rho delta x y).length) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SchmidtSpinorResources.raw_spinors
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 simpa only [SchmidtSpinorData.input_eq,SchmidtSpinorData.output,SchmidtSpinorData.columnWord] using hM rho delta x y

-- The actual output's first-column values are precisely the original
-- Schmidt spinorData at delta/2048, with the same conditional error.
example :
 ∃ (states : ℕ) (P : SchmidtSpinorResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : VectorNormRadiusData.Vec),
 Runs M (SchmidtSpinorData.input rho delta x y) (SchmidtSpinorData.output rho delta x y)
  (coef*SchmidtSpinorResources.sizeBudget P (SchmidtSpinorData.input rho delta x y).length)
  (coef*SchmidtSpinorResources.sizeBudget P (SchmidtSpinorData.input rho delta x y).length) ∧
 (∀ (z : VectorNormRadiusData.Vec), z=x ∨ z=y → ∀ (i : Fin 2),
  RedundantCayley.values (SchmidtSpinorData.frameMatrix rho delta z i 0)=RationalSchmidtCoordinates.spinorData
   (VectorNormRadiusData.values z) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) i) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  ∀ (z : VectorNormRadiusData.Vec), z=x ∨ z=y → ∀ (i : Fin 2),
   ‖gaussianRatComplex (RedundantCayley.values (SchmidtSpinorData.frameMatrix rho delta z i 0))-
    cartesianSpinor (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values z)) i‖ ≤
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/1024) := SchmidtSpinorResources.raw_certified

example (P : SchmidtSpinorResources.Constants) {m n : ℕ} (h:m ≤ n) :
 SchmidtSpinorResources.sizeBudget P m ≤ SchmidtSpinorResources.sizeBudget P n :=
 SchmidtSpinorResources.sizeBudget_mono P h
end QuantumAlgorithmResearchTests.SchmidtSpinorResourcesRegression

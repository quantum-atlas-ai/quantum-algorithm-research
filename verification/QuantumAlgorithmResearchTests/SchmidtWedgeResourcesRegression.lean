import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtWedgeResources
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
namespace QuantumAlgorithmResearchTests.SchmidtWedgeResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The full matrix is read and its determinant-like wedge is physically
-- computed. No four Gaussian slices, product or arithmetic run is supplied.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ A : MatrixCodec.Matrix,
 Runs M (GaussianCodec.encode (A 0 0)++(GaussianCodec.encode (A 0 1)++
  (GaussianCodec.encode (A 1 0)++GaussianCodec.encode (A 1 1))))
  (GaussianCodec.encode (SchmidtWedgeData.subGaussian
   (SchmidtWedgeData.product (A 0 0) (A 1 1)) (SchmidtWedgeData.product (A 0 1) (A 1 0))))
  (coef*(1+(MatrixCodec.encode A).length)^6) (coef*(1+(MatrixCodec.encode A).length)^6) :=
 SchmidtWedgeResources.raw_matrix_wedge

-- One actual machine precedes all eight original fractions. Its same output
-- is the original wedge at delta/2048, without supplied frames or spinors.
example :
 ∃ (states : ℕ) (P : SchmidtWedgeResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
  (SchmidtWedgeData.originalOutput rho delta x y)
  (coef*SchmidtWedgeResources.sizeBudget P (SchmidtWedgeData.originalInput rho delta x y).length)
  (coef*SchmidtWedgeResources.sizeBudget P (SchmidtWedgeData.originalInput rho delta x y).length) ∧
 RedundantCayley.values (SchmidtWedgeData.originalWedge rho delta x y)=RationalSchmidtCoordinates.wedgeData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta/2048) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1 →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  ‖gaussianRatComplex (RedundantCayley.values (SchmidtWedgeData.originalWedge rho delta x y))-
   RationalSchmidtCoordinates.wedge (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/128 ∧
  (0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
   1/8 ≤ ‖gaussianRatComplex (RedundantCayley.values (SchmidtWedgeData.originalWedge rho delta x y))‖)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SchmidtWedgeResources.raw_certified
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 simpa only [SchmidtWedgeData.originalInput,SchmidtSpinorData.input_eq] using hM rho delta x y

example (P : SchmidtWedgeResources.Constants) {m n : ℕ} (h:m ≤ n) :
 SchmidtWedgeResources.sizeBudget P m ≤ SchmidtWedgeResources.sizeBudget P n :=
 SchmidtWedgeResources.sizeBudget_mono P h
end QuantumAlgorithmResearchTests.SchmidtWedgeResourcesRegression

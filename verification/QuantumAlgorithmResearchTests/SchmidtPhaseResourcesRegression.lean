import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseResources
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
namespace QuantumAlgorithmResearchTests.SchmidtPhaseResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- One machine accepts every Gaussian, including unreduced cancellation zero.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z : RedundantCayley.Gaussian,
 Runs M (GaussianCodec.encode z) (GaussianCodec.encode (SchmidtPhaseData.phaseResult z))
  (coef*SchmidtPhaseResources.phaseBudget (GaussianCodec.encode z).length)
  (coef*SchmidtPhaseResources.phaseBudget (GaussianCodec.encode z).length) :=
 SchmidtPhaseResources.raw_phase

-- The machine is chosen before the eight original fractions; no phase,
-- wedge, zero flag, norm lower bound or execution witness is supplied.
example :
 ∃ (states : ℕ) (P : SchmidtPhaseResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
  (SchmidtPhaseData.originalOutput rho delta x y)
  (coef*SchmidtPhaseResources.sizeBudget P (SchmidtPhaseData.originalInput rho delta x y).length)
  (coef*SchmidtPhaseResources.sizeBudget P (SchmidtPhaseData.originalInput rho delta x y).length) ∧
 RedundantCayley.values (SchmidtPhaseData.originalPhase rho delta x y)=RationalSchmidtCoordinates.phaseData
  (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 ‖gaussianRatComplex (RedundantCayley.values (SchmidtPhaseData.originalPhase rho delta x y))‖=1 ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1 →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  ‖gaussianRatComplex (RedundantCayley.values (SchmidtPhaseData.originalPhase rho delta x y))-
   RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)‖ ≤
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/8) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SchmidtPhaseResources.raw_certified
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 simpa only [SchmidtPhaseData.originalInput,SchmidtWedgeData.originalInput,SchmidtSpinorData.input_eq] using hM rho delta x y

example (P : SchmidtPhaseResources.Constants) {m n : ℕ} (h:m ≤ n) :
 SchmidtPhaseResources.sizeBudget P m ≤ SchmidtPhaseResources.sizeBudget P n :=
 SchmidtPhaseResources.sizeBudget_mono P h
end QuantumAlgorithmResearchTests.SchmidtPhaseResourcesRegression

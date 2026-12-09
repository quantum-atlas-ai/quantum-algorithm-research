import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.OriginalFrameResourcesRegression

-- One actual preparation machine precedes every original rho, delta and
-- vector. The runtime count/vector word is physically produced, without R,
-- count, field slices, headers or subroutine executions supplied as input.
example :
 ∃ (states : ℕ) (P : OriginalFrameResources.PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : OriginalFrameData.Vec),
 Runs M (GaussianCodec.encode (rho,delta)++VectorNormRadiusData.encode x)
  (natBits (OriginalFrameData.count rho delta x)++VectorNormRadiusData.encode x)
  (coef*OriginalFrameResources.preparationSize P (OriginalFrameData.input rho delta x).length)
  (coef*OriginalFrameResources.preparationSize P (OriginalFrameData.input rho delta x).length) :=
 OriginalFrameResources.raw_prepare

-- This final machine includes both the real preparation and the entire
-- actual frame execution. The matrix value is the original data, at its
-- original computed radius and exact original precision count.
example :
 ∃ (states : ℕ) (P : OriginalFrameResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : OriginalFrameData.Vec),
 Runs M (OriginalFrameData.input rho delta x) (MatrixCodec.encode (OriginalFrameData.matrix rho delta x))
  (coef*OriginalFrameResources.sizeBudget P (OriginalFrameData.input rho delta x).length)
  (coef*OriginalFrameResources.sizeBudget P (OriginalFrameData.input rho delta x).length) ∧
 OriginalFrameData.matrixValues rho delta x=RationalFrameCoordinates.data (VectorNormRadiusData.values x)
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho→0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta→
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)→
  PellRationalSelection.Approximates (OriginalFrameData.matrixValues rho delta x)
   (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)))
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=OriginalFrameResources.raw_certified
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x
 simpa only [OriginalFrameData.output_eq_encode] using hM rho delta x

example (P : OriginalFrameResources.PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 OriginalFrameResources.preparationSize P m ≤ OriginalFrameResources.preparationSize P n :=
 OriginalFrameResources.preparationSize_mono P h
example (P : OriginalFrameResources.Constants) {m n : ℕ} (h:m ≤ n) :
 OriginalFrameResources.sizeBudget P m ≤ OriginalFrameResources.sizeBudget P n :=
 OriginalFrameResources.sizeBudget_mono P h

end QuantumAlgorithmResearchTests.OriginalFrameResourcesRegression

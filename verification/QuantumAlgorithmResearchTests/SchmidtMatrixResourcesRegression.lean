import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtMatrixResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SchmidtMatrixResourcesRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- A fixed actual prepared machine consumes just the stored phase and root,
-- including total zero-root inputs, and emits the actual matrix codec.
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (z : RedundantCayley.Gaussian) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (GaussianCodec.encode z++RedundantGridTable.encode s)
  (MatrixCodec.encode (SchmidtMatrixData.matrix z s))
  (coef*(1+(SchmidtMatrixData.input z s).length)^6)
  (coef*(1+(SchmidtMatrixData.input z s).length)^6) := SchmidtMatrixResources.raw_prepared_matrix

-- The original input alone drives the complete phase, root and matrix work.
-- The conditional approximation describes that exact same produced matrix.
example :
 ∃ (states : ℕ) (P : SchmidtMatrixResources.PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : SchmidtSpinorData.Vec),
 Runs M (GaussianCodec.encode (rho,delta)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
  (MatrixCodec.encode (SchmidtMatrixData.originalMatrix rho delta x y))
  (coef*SchmidtMatrixResources.sizeBudget P (SchmidtMatrixData.originalInput rho delta x y).length)
  (coef*SchmidtMatrixResources.sizeBudget P (SchmidtMatrixData.originalInput rho delta x y).length) ∧
 SchmidtMatrixData.valuesMatrix (SchmidtMatrixData.phase rho delta x y) (SchmidtMatrixData.root delta)=
  RationalSchmidtCoordinates.data (VectorNormRadiusData.values x) (VectorNormRadiusData.values y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho → 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta ≤ 1 →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
    (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) →
  PellRationalSelection.Approximates (SchmidtMatrixData.valuesMatrix (SchmidtMatrixData.phase rho delta x y) (SchmidtMatrixData.root delta))
   (UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase (VectorNormRadiusData.values x) (VectorNormRadiusData.values y)))
   (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=SchmidtMatrixResources.raw_certified
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 simpa only [SchmidtMatrixData.originalInput,SchmidtPhaseData.originalInput,SchmidtWedgeData.originalInput,
  SchmidtSpinorData.input_eq,SchmidtMatrixData.originalOutput,SchmidtMatrixData.originalMatrix,SchmidtMatrixData.output] using hM rho delta x y

example (P : SchmidtMatrixResources.PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 SchmidtMatrixResources.sizeBudget P m ≤ SchmidtMatrixResources.sizeBudget P n :=
 SchmidtMatrixResources.sizeBudget_mono P h
end QuantumAlgorithmResearchTests.SchmidtMatrixResourcesRegression

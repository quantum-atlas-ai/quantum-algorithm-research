import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeBernstein
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric


/-!
Strict consumers of the explicitly constructed complete Bernstein arrays.
The coefficients are the actual source-derived matrices; no external matrix
reconstruction, source energy, or coordinate-mass identity is assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeBernsteinRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric ThreeLevelScaledRealGauge ThreeLevelFullCubeGram
open ThreeLevelFullCubeBernstein
set_option autoImplicit false
set_option warningAsError true
noncomputable section

example : sourceDegree = ![2,2,1,1,1] := rfl
example : gramDegree = ![4,4,2,2,2] := rfl
example : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) = 72 := sourceCoefficientIndex_card
example : Fintype.card (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) = 675 := gramCoefficientIndex_card

/-- Every source coefficient has all 96 rows and all 15 complex columns. -/
example (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree) :
    Matrix (Fin 96) (Fin 15) ℂ := cubeSourceCoefficient σ index

/-- All 72 matrices reconstruct the literal complete source for every real z. -/
theorem complete_source_reconstruction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex sourceDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight sourceDegree index z • cubeSourceCoefficient σ index) = cubeStack σ z :=
  sourceCoefficient_cubeStack σ z

/-- Every cross term of the complex Gram is retained. -/
theorem complete_gram_reconstruction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    (∑ index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.weight gramDegree index z • cubeCoefficient σ index) =
        (cubeStack σ z)ᴴ * cubeStack σ z :=
  matrixValue_cubeCoefficient σ z

/-- The original actual Gaussian-gradient Gram is the physical specialization. -/
theorem actual_complete_complex_gram (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (cubeCoefficient σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) =
      (scaledGradientStack σ S s)ᴴ * scaledGradientStack σ S s :=
  (matrixValue_cubeCoefficient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)).trans
    (cubeGram_cubePoint σ S s hS hs)

/-- Exact original physical energy on arbitrary complex fast coordinates. -/
theorem actual_complete_energy (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (c d : ℂ) (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue gramDegree (cubeCoefficient σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s))
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y := by
  rw [matrixValue_cubeCoefficient]
  exact cubeGram_fullCoordinates σ S s hS hs c d Y hY

#print axioms complete_source_reconstruction
#print axioms complete_gram_reconstruction
#print axioms actual_complete_complex_gram
#print axioms actual_complete_energy
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeBernsteinRegression

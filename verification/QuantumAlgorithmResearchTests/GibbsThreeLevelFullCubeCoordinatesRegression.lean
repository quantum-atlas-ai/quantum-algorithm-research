import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-! Strict arbitrary-complex-vector consumers of the actual coordinate chart,
full matrix extensionality, the five-variable source, and the reference mass. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCoordinatesRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm ThreeLevelScaledRealGauge Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource ThreeLevelFullCubeGram ThreeLevelFullCubeCoordinates

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- Every complex vector is represented by an actual fast input, with its
original first two coefficients retained exactly. -/
theorem arbitrary_complex_vector (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    ∃ Y : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates (u 0) (u 1) Y = u :=
  ⟨coordinateInput u, coordinateInput_isFast σ u, fullCoordinates_coordinateInput u⟩

theorem literal_fast_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (fun j => if j = 0 then 0 else if j = 1 then 0 else u j)) ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates (u 0) (u 1)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (fun j => if j = 0 then 0 else if j = 1 then 0 else u j)) = u :=
  ⟨coordinateInput_isFast σ u, fullCoordinates_coordinateInput u⟩

/-- Full matrix equality follows from actions on actual complex inputs,
without a separate spanning hypothesis. -/
theorem literal_rectangular_ext {ι : Type*} (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (M N : Matrix ι (Fin 15) ℂ)
    (h : ∀ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y → ∀ a,
      (M *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a = (N *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a) : M = N :=
  matrix_eq_of_fullCoordinates_apply σ M N h

/-- The derived equality retains every complex off-diagonal Gram entry. -/
theorem literal_gram_ext {ι : Type*} [Fintype ι] (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (M N : Matrix ι (Fin 15) ℂ)
    (h : ∀ (c d : ℂ) (Y : Operator 4), Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y →
      M *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y = N *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) :
    Mᴴ*M = Nᴴ*N := by
  rw [matrix_eq_of_fullCoordinates σ M N h]

theorem complete_polynomial_action (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ)
    (u : Fin 15 → ℂ) (k : Fin 6) (i j : Fin 4) :
    (cubeStack σ z *ᵥ u) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource.cubeSource σ z (u 0) (u 1) (coordinateInput u) k i j := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.sourceIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.rowIndex_stackIndex, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.columnIndex_stackIndex] using
    cubeStack_allCoordinates σ z u (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j)

theorem actual_arbitrary_vector_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) (k : Fin 6) (i j : Fin 4) :
    (cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s) *ᵥ u) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerForm.stackIndex k i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (∑ q, u q • scaledInput σ S s q) i j :=
  cubeStack_allCoordinates_actualGradient σ S s hS hs u k i j

theorem actual_arbitrary_vector_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s))ᴴ * cubeStack σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S s)) u =
      ∑ k : Fin 6, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k
        (∑ q, u q • scaledInput σ S s q)) :=
  cubeGram_allCoordinates_actualGradient σ S s hS hs u

theorem unchanged_nonorthonormal_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric u =
      Complex.normSq (u 0) + Complex.normSq (u 1) +
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (fastVector u)) :=
  cornerMetric_allCoordinates σ u

#print axioms arbitrary_complex_vector
#print axioms literal_fast_input
#print axioms literal_rectangular_ext
#print axioms literal_gram_ext
#print axioms complete_polynomial_action
#print axioms actual_arbitrary_vector_source
#print axioms actual_arbitrary_vector_mass
#print axioms unchanged_nonorthonormal_mass

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCoordinatesRegression

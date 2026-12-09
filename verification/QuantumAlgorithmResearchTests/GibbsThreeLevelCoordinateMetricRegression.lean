import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm


/-! Strict full-complex consumers of the actual corner reference mass. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCoordinateMetricRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian

open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelWordDual
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem complete_complex_rectangular_gram {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℂ) (z : n → ℂ) :
    (star z ⬝ᵥ ((Aᴴ*A) *ᵥ z)).re =
      ∑ k, Complex.normSq ((A *ᵥ z) k) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.quadratic_gram_eq_sum_normSq A z

/-- Nonreal off-diagonal entries and nonreal test coefficients are retained. -/
theorem nonreal_rectangular_example :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic
      ((!![(1:ℂ), Complex.I; 0, 1])ᴴ * !![(1:ℂ), Complex.I; 0, 1])
      (![Complex.I, 1]) = 5 := by
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.quadratic_gram_eq_sum_normSq]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.normSq_apply]

theorem actual_reference_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) =
      Complex.normSq c + Complex.normSq d + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY

/-- Every complex input can be projected internally; no external basis
or spanning premise is supplied by this consumer. -/
theorem actual_projected_reference_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d _ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart_isFast σ X)

theorem complete_actual_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) =
      c • (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pOne+Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo) + d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo + Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.literalCombination_fullCoordinates σ c d Y hY

theorem projected_actual_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X)) =
      c • (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pOne+Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo) + d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.literalCombination_fullCoordinates σ c d _ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart_isFast σ X)

theorem first_population_coordinates (c d : ℂ) (Y : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y 0 = c ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y 1 = d :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates_zero c d Y, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates_one c d Y⟩

/-- The proven literal residuals now bound the actual coordinate mass,
without an external identification of that mass. -/
theorem actual_mass_in_frozen_gram (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic_bounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram 1 34
    (by simpa only [one_smul] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_lower_posSemidef)
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_upper_posSemidef (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y)
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY] at h
  simpa only [one_mul] using h

#print axioms complete_complex_rectangular_gram
#print axioms nonreal_rectangular_example
#print axioms actual_reference_mass
#print axioms actual_projected_reference_mass
#print axioms complete_actual_input
#print axioms projected_actual_input
#print axioms first_population_coordinates
#print axioms actual_mass_in_frozen_gram

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelCoordinateMetricRegression

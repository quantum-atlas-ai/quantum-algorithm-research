import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientStructure
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


/-! Strict full-complex consumers of canonical coefficient shape, all-real-cube
gauge structure, and the original finite residual families. No PSD premise is
supplied to these structural statements. -/

open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCoefficientStructureRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
open ThreeLevelRealStructure Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein ThreeLevelFullCubeGram
open ThreeLevelFullCubeBernstein ThreeLevelFullCubeFiniteReduction
open ThreeLevelFullCubeCoefficientStructure

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- Full conjugate-transpose equality, including imaginary off-diagonal entries. -/
theorem every_base_coefficient_hermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    (cubeCoefficient σ index)ᴴ = cubeCoefficient σ index :=
  cubeCoefficient_isHermitian σ index

theorem every_real_cube_gram_hermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) :
    (cubeGram σ z)ᴴ = cubeGram σ z := cubeGram_isHermitian σ z

/-- This holds for every real five-vector, including points outside the cube. -/
theorem every_real_cube_fixed_gauge (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (z : Fin 5 → ℝ) (i j : Fin 15) :
    (((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * cubeGram σ z * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) i j).im = 0 :=
  cubeGram_gauge_real σ z i j

theorem every_base_coefficient_fixed_gauge (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) (i j : Fin 15) :
    (((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * cubeCoefficient σ index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) i j).im = 0 :=
  cubeCoefficient_gauge_real σ index i j

/-- Each of the81 ordered complex cross products is retained. -/
theorem every_ordered_source_cross_product (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (t u : Fin 9) (i j : Fin 15) :
    (((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * ((sourcePiece σ t)ᴴ * sourcePiece σ u) *
      Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) i j).im = 0 :=
  sourcePiece_cross_gauge_real σ t u i j

theorem original_reference_metric_structure :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetricᴴ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric ∧
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  ⟨cornerMetric_isHermitian, cornerMetric_gauge_real⟩

/-- Selective lower degrees use their actual dependent canonical index type. -/
theorem every_canonical_lower_occurrence (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (m : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) :
    (lowerCoefficient σ m index)ᴴ = lowerCoefficient σ m index ∧
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      lowerCoefficient σ m index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  ⟨lowerCoefficient_isHermitian σ m index, lowerCoefficient_gauge_real σ m index⟩

theorem every_canonical_upper_occurrence (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (B : ℝ)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) :
    (upperCoefficient σ B index)ᴴ = upperCoefficient σ B index ∧
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      upperCoefficient σ B index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  ⟨upperCoefficient_isHermitian σ B index, upperCoefficient_gauge_real σ B index⟩

/-- The existing fixed phase change preserves every complex vector exactly. -/
theorem arbitrary_complex_lower_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex (lowerDegree σ)) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * lowerCoefficient σ 1 index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)
      (fun j => star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * u j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (lowerCoefficient σ 1 index) u :=
  quadratic_fixedGauge_inverse (lowerCoefficient σ 1 index) u

theorem arbitrary_complex_upper_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (index : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex gramDegree) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * upperCoefficient σ 34 index * Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)
      (fun j => star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * u j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (upperCoefficient σ 34 index) u :=
  quadratic_fixedGauge_inverse (upperCoefficient σ 34 index) u

#print axioms every_base_coefficient_hermitian
#print axioms every_real_cube_gram_hermitian
#print axioms every_real_cube_fixed_gauge
#print axioms every_base_coefficient_fixed_gauge
#print axioms every_ordered_source_cross_product
#print axioms original_reference_metric_structure
#print axioms every_canonical_lower_occurrence
#print axioms every_canonical_upper_occurrence
#print axioms arbitrary_complex_lower_input
#print axioms arbitrary_complex_upper_input
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeCoefficientStructureRegression

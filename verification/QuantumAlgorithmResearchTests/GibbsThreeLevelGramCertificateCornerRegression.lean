import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual


set_option backward.isDefEq.respectTransparency false

/-! Strict physical-source and full-complex scalar-corner consumers. -/

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelGramCertificateCornerRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner

set_option autoImplicit false
set_option warningAsError true

theorem both_full_complex_bounds :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_sandwich

theorem lower_full_complex_input (z : Fin 15 → ℂ) :
    0 ≤ star z ⬝ᵥ ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric) *ᵥ z) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_lower_posSemidef.dotProduct_mulVec_nonneg z

theorem upper_full_complex_input (z : Fin 15 → ℂ) :
    0 ≤ star z ⬝ᵥ (((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric -
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack) *ᵥ z) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_upper_posSemidef.dotProduct_mulVec_nonneg z

theorem actual_gaussian_source_columns (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (a : Fin 96) (c : Fin 15) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack a c =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun _ => 0) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput c)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack_eq_actualGradient σ a c

theorem arbitrary_complex_actual_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (a : Fin 96) (z : Fin 15 → ℂ) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack *ᵥ z) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun _ => 0) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack_mulVec_eq_actualGradient σ a z

theorem actual_population_inputs :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput 0 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pOne + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput 1 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput_zero, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput_one⟩

theorem actual_six_original_sources (a : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalSource a = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source a :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalSource_eq_source a

theorem nonorthonormal_fast_metric :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.metricReal 6 6 = (16/27 : ℚ) ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.metricReal 6 7 = (2/27 : ℚ) := by
  decide +kernel

theorem lower_exact_incidence :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric =
      (1/1458 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive521 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_lower_identity

theorem upper_exact_incidence :
    (34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack.conjTranspose * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack =
      (1/729 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.primitive878 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerGram_upper_identity

#print axioms both_full_complex_bounds
#print axioms actual_gaussian_source_columns
#print axioms arbitrary_complex_actual_input
#print axioms actual_population_inputs
#print axioms nonorthonormal_fast_metric
#print axioms lower_exact_incidence
#print axioms upper_exact_incidence

end QuantumAlgorithmResearchTests.GibbsThreeLevelGramCertificateCornerRegression

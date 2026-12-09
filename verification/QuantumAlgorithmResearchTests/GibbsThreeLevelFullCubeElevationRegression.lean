import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeElevation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge


/-! Strict consumers of exact rational axis lifts and full complex tensor transport. -/

open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeElevationRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein ThreeLevelFullCubeElevation

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem degree_two_to_three (j : Fin 3) (x : ℝ) :
    (∑ i : Fin 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 3 i x * (rationalElevation 2 3 i j : ℝ)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 2 j x :=
  raiseTwoToThree.reconstruction j x

theorem degree_four_to_six (j : Fin 5) (x : ℝ) :
    (∑ i : Fin 7, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 6 i x * (rationalElevation 4 6 i j : ℝ)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 4 j x :=
  raiseFourToSix.reconstruction j x

theorem degree_four_to_nine (j : Fin 5) (x : ℝ) :
    (∑ i : Fin 10, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 9 i x * (rationalElevation 4 9 i j : ℝ)) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 4 j x :=
  raiseFourToNine.reconstruction j x

/-- Reconstruction needs neither cube membership nor positive matrix coefficients. -/
theorem arbitrary_complex_matrix_polynomial (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ) (z : Fin 5 → ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue raised (elevate degree raised axes C) z = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue degree C z :=
  matrixValue_elevate degree raised axes C z

theorem unchanged_reference_metric (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (M : Matrix (Fin 15) (Fin 15) ℂ) (m B : ℝ) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    elevate degree raised axes (fun j => C j - m • M) i =
      elevate degree raised axes C i - m • M ∧
    elevate degree raised axes (fun j => B • M - C j) i =
      B • M - elevate degree raised axes C i :=
  ⟨elevate_lower_residual degree raised axes C M m i,
    elevate_upper_residual degree raised axes C M B i⟩

theorem supplied_psd_is_preserved (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (i : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex raised) :
    (elevate degree raised axes C i).PosSemidef :=
  elevate_posSemidef degree raised axes C hC i

theorem all_complex_quadratic_inputs (degree raised : Fin 5 → ℕ)
    (axes : ∀ k, AxisElevation (degree k) (raised k))
    (C : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.CoefficientIndex degree → Matrix (Fin 15) (Fin 15) ℂ)
    (z : Fin 5 → ℝ) (u : Fin 15 → ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue raised (elevate degree raised axes C) z) u =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.matrixValue degree C z) u := by
  rw [matrixValue_elevate]

/-- A nontrivial interior rational entry detects the transform orientation. -/
theorem interior_entry_and_convex_row :
    rationalElevation 4 9 4 2 = (10/21 : ℚ) ∧
      (∑ j : Fin 5, (rationalElevation 4 9 4 j : ℝ)) = 1 := by
  refine ⟨?_, raiseFourToNine.row_sum 4⟩
  norm_num [rationalElevation, Nat.choose]

#print axioms degree_two_to_three
#print axioms degree_four_to_six
#print axioms degree_four_to_nine
#print axioms arbitrary_complex_matrix_polynomial
#print axioms unchanged_reference_metric
#print axioms supplied_psd_is_preserved
#print axioms all_complex_quadratic_inputs
#print axioms interior_entry_and_convex_row

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeElevationRegression

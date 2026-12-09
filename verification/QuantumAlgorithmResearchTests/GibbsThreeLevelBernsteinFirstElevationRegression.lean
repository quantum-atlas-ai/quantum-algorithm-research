import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace


open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinFirstElevationRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem first_axis_exact (k : Fin 5) (A : ℝ) :
    (∑ i : Fin 7, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 6 i A *
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevationWeight i k : ℝ)) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 4 k A :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.univariate_reconstruction k A

theorem convex_rows (i : Fin 7) :
    (∀ k : Fin 5, (0 : ℝ) ≤ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevationWeight i k : ℝ)) ∧
      (∑ k : Fin 5, (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevationWeight i k : ℝ)) = 1 :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevationWeight_nonneg i, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevationWeight_sum i⟩

theorem full_complex_source_gram (B U V : Matrix (Fin 96) (Fin 15) ℂ) (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.coefficientForm (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.gramPieces B U V)) A p =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialStack B U V A p)ᴴ *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialStack B U V A p :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue_gram B U V A p

theorem composed_polynomial_is_exact
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ) (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateBoth C) A p = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceMatrixValue C A p :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue_elevateBoth C A p

theorem all_six_products_are_elevated
    (H : Fin 6 → Matrix (Fin 15) (Fin 15) ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.coefficientForm H = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateBoth (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.coefficientForm H) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.coefficientForm_eq_elevateBoth H

theorem all_complex_psd_coefficients_preserved
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ i j, (C i j).PosSemidef) (i : Fin 7) (j : Fin 4) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateBoth C i j).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateBoth_posSemidef C hC i j

theorem full_closed_square_psd
    (C : Fin 7 → Fin 4 → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ i j, (C i j).PosSemidef) (A p : ℝ)
    (hA : 0 ≤ A ∧ A ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue C A p).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue_posSemidef C hA hp hC

theorem endpoint_coefficients_preserved
    (C : Fin 5 → Fin 4 → Matrix (Fin 15) (Fin 15) ℂ) (j : Fin 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateCoefficients C 0 j = C 0 j ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateCoefficients C 6 j = C 4 j := by
  constructor
  · change (∑ k : Fin 5, ((![1,0,0,0,0] : Fin 5 → ℚ) k : ℝ) • C k j) = C 0 j
    norm_num [Fin.sum_univ_succ]
  · change (∑ k : Fin 5, ((![0,0,0,0,1] : Fin 5 → ℚ) k : ℝ) • C k j) = C 4 j
    norm_num [Fin.sum_univ_succ]

theorem reconstruction_outside_square
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.elevateBoth C) (-2) 3 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceMatrixValue C (-2) 3 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinFirstElevation.faceMatrixValue_elevateBoth C (-2) 3

#print axioms first_axis_exact
#print axioms convex_rows
#print axioms full_complex_source_gram
#print axioms composed_polynomial_is_exact
#print axioms all_six_products_are_elevated
#print axioms all_complex_psd_coefficients_preserved
#print axioms full_closed_square_psd
#print axioms endpoint_coefficients_preserved
#print axioms reconstruction_outside_square

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinFirstElevationRegression

import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace


open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinElevationRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem exact_six_product_weights (t : Fin 6) (A p : ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 4,
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 4 i A *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.univariateWeight 3 j p) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.coefficientWeight t i j) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialWeight t A p :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.coefficientWeight_reconstruction t A p

theorem whole_complex_gram (B U V : Matrix (Fin 96) (Fin 15) ℂ) (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.coefficientForm (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.gramPieces B U V)) A p =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialStack B U V A p)ᴴ *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialStack B U V A p :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue_gram B U V A p

theorem original_polynomial_unchanged
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ) (A p : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients C) A p =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceMatrixValue C A p :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue_elevateCoefficients C A p

theorem exact_elevated_six_product_coefficients
    (H : Fin 6 → Matrix (Fin 15) (Fin 15) ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.coefficientForm H =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.coefficientForm H) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.coefficientForm_eq_elevateCoefficients H

theorem complex_psd_preserved
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ i j, (C i j).PosSemidef) (i : Fin 5) (j : Fin 4) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients C i j).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients_posSemidef C hC i j

theorem positive_coefficients_on_closed_square
    (C : Fin 5 → Fin 4 → Matrix (Fin 15) (Fin 15) ℂ)
    (hC : ∀ i j, (C i j).PosSemidef) (A p : ℝ)
    (hA : 0 ≤ A ∧ A ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue C A p).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue_posSemidef C hA hp hC

theorem endpoints_are_retained
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ) (i : Fin 5) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients C i 0 = C i 0 ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients C i 3 = C i 2 :=
  ⟨rfl, rfl⟩

theorem negative_parameters_still_reconstruct
    (C : Fin 5 → Fin 3 → Matrix (Fin 15) (Fin 15) ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.elevateCoefficients C) (-1) 3 =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.faceMatrixValue C (-1) 3 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinElevation.faceMatrixValue_elevateCoefficients C (-1) 3

#print axioms exact_six_product_weights
#print axioms whole_complex_gram
#print axioms original_polynomial_unchanged
#print axioms exact_elevated_six_product_coefficients
#print axioms complex_psd_preserved
#print axioms positive_coefficients_on_closed_square
#print axioms endpoints_are_retained
#print axioms negative_parameters_still_reconstruct

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelBernsteinElevationRegression

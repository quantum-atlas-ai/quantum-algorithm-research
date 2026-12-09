import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitives
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate


set_option backward.isDefEq.respectTransparency false

/-!
Strict consumers for the selected original-complex primitive IDs 0 through 15.
The arbitrary complex vector is retained in the quadratic-form conclusion.
These consumers do not assume a canonical coefficient incidence.
-/

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubePrimitivesRegression
open Matrix
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitiveData
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitives

set_option autoImplicit false
set_option warningAsError true

theorem bounded_family_card : Fintype.card (Fin 16) = 16 := by decide

theorem every_selected_primitive (i : Fin 16) :
    (primitive i : Matrix (Fin 15) (Fin 15) ℂ).PosSemidef :=
  primitive_posSemidef i

theorem arbitrary_complex_quadratic (i : Fin 16) (z : Fin 15 → ℂ) :
    0 ≤ star z ⬝ᵥ ((primitive i : Matrix (Fin 15) (Fin 15) ℂ) *ᵥ z) :=
  primitive_quadratic_nonneg i z

theorem first_index_is_primitive0 : primitive 0 = primitive0 := rfl

theorem last_index_is_primitive15 : primitive 15 = primitive15 := rfl

theorem primitive0_is_original_complex :
    primitive0 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts primitive0Real primitive0Imag := rfl

theorem primitive0_reverse_gauge :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts primitive0Real primitive0Imag : Matrix (Fin 15) (Fin 15) ℂ) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational0 :=
  primitive0_eq_phaseGauge

theorem primitive0_imaginary_orientation :
    primitive0Imag 0 2 = -9072 ∧ primitive0Imag 2 0 = 9072 := by
  decide +kernel

theorem changed_matrix_is_rejected :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL (fun i j => if i = 0 ∧ j = 0 then rational0 i j + 1 else rational0 i j)
      lower0 diagonal0 = false := by
  decide +kernel

theorem negative_diagonal_is_rejected :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational0 lower0 (fun i => if i = 0 then -diagonal0 i else diagonal0 i) =
      false := by
  decide +kernel

#print axioms every_selected_primitive
#print axioms arbitrary_complex_quadratic
#print axioms primitive0_reverse_gauge
#print axioms primitive0_imaginary_orientation
#print axioms changed_matrix_is_rejected
#print axioms negative_diagonal_is_rejected

end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubePrimitivesRegression

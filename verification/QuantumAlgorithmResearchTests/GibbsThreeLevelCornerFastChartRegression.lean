import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockInvariantForm


/-! Strict consumers of the actual fast-space chart and its source transport. -/

open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCornerFastChartRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart

set_option autoImplicit false
set_option warningAsError true

theorem full_complex_projection (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart (Equiv.refl (Fin 3)) X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_fastCoordinates X

theorem all_label_orders (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_fastCoordinates_perm σ X

theorem actual_fast_spanning (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) (hX : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ X) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X) = X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_of_IsFast σ X hX

theorem fast_space_exact_image (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ X ↔ ∃ z : Fin 15 → ℂ,
      z 0 = 0 ∧ z 1 = 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z = X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.IsFast_iff_literalCombination σ X

theorem actual_fast_coordinates_unique (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) (hX : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ X) :
    ∃! z : Fin 15 → ℂ, z 0 = 0 ∧ z 1 = 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z = X := by
  refine ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X, ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_first_zero X,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_second_zero X, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.literalCombination_of_IsFast σ X hX⟩, ?_⟩
  intro z hz
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fast_coordinates_unique X z hz.1 hz.2.1 hz.2.2

theorem inverse_on_every_fast_coordinate (z : Fin 15 → ℂ)
    (h0 : z 0 = 0) (h1 : z 1 = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z) = z :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_literalCombination z h0 h1

theorem actual_zero_energy_fast_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4)
    (hX : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ X) (a : Fin 96) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun _ => 0) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.actual_fast_gradient_chart σ X hX a

theorem first_two_coordinates_vanish (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X 0 = 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates X 1 = 0 :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_first_zero X, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCornerFastChart.fastCoordinates_second_zero X⟩

#print axioms full_complex_projection
#print axioms actual_fast_spanning
#print axioms fast_space_exact_image
#print axioms actual_fast_coordinates_unique
#print axioms actual_zero_energy_fast_source

end QuantumAlgorithmResearchTests.GibbsThreeLevelCornerFastChartRegression

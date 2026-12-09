import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelScaledRealGauge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelWordDual
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric ThreeLevelRealStructure
open ThreeLevelFastRealGauge ThreeLevelScaledRealGauge Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein
open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelRealGaugeRegression

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem fixed_fast_columns (j : Fin 15) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalInput j)) :=
  gaugedInput_rotated_real j

theorem arbitrary_complex_coordinate_inverse (z : Fin 15 → ℂ) :
    (∑ j, (star (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j) * z j) • gaugedInput j) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.literalCombination z :=
  gaugedInput_combination_inverse z

theorem full_complex_gram_congruence (C : Fin 6 → Fin 15 → Operator 4) :
    (operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j))ᴴ *
      operatorStack (fun k j => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases j • C k j) =
      (Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ * ((operatorStack C)ᴴ*operatorStack C) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases :=
  gauged_operatorStack_gram C

theorem all_energy_orders (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((literalGradientStack σ E)ᴴ*literalGradientStack σ E) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  actual_literal_gram_gauge_real σ E

theorem physical_scaled_columns (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  actual_scaled_gram_gauge_real σ S s

theorem negative_spacings (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) :
    IsEntrywiseReal ((Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases)ᴴ *
      ((scaledGradientStack σ (-2) (-3))ᴴ*scaledGradientStack σ (-2) (-3)) *
        Matrix.diagonal Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phases) :=
  actual_scaled_gram_gauge_real σ (-2) (-3)

theorem actual_complex_source_reconstruction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource σ S s c d Y k =
      ∑ j, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y j •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s) k (scaledInput σ S s j) :=
  scaledSource_eq_column_sum σ S s c d Y hY k

theorem complete_metric_and_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast σ Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ∧
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare σ S s c d Y :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.cornerMetric_fullCoordinates_quadratic σ c d Y hY,
    scaledGram_fullCoordinates_quadratic σ S s c d Y hY⟩


theorem actual_residuals_close_the_form (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s m B : ℝ)
    (hlower : ((scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s -
      m • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef)
    (hupper : (B • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric -
      (scaledGradientStack σ S s)ᴴ*scaledGradientStack σ S s).PosSemidef) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B :=
  scaledStackBounds_of_actual_residuals σ S s m B hlower hupper

#print axioms fixed_fast_columns
#print axioms arbitrary_complex_coordinate_inverse
#print axioms full_complex_gram_congruence
#print axioms all_energy_orders
#print axioms physical_scaled_columns
#print axioms negative_spacings
#print axioms actual_complex_source_reconstruction
#print axioms complete_metric_and_source
#print axioms actual_residuals_close_the_form

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelRealGaugeRegression

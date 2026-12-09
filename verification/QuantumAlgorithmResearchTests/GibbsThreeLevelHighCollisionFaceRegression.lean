import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionCoefficientTables


/-! Independent consumers of the actual order012 high-cluster collision-face certificate. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain ThreeLevelWordDual
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric ThreeLevelHighCollisionFace
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein ThreeLevelPhysicalBridge
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace (polynomialStack)
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelHighCollisionFaceRegression

set_option autoImplicit false
set_option warningAsError true

theorem all_orders_source_identity (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S : ℝ) (k : Fin 6)
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S 0) k X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.faceGradient σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight S : ℂ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain S : ℂ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.actualGradient_collision_face σ S k X

theorem exact_cube_face (S : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.cubePoint S 0 = ![Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight S,1,Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude S,1,1] :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.cubePoint_collision_face S

theorem every_complex_residual_on_rectangle {G q : ℝ}
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram G q - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram G q).PosSemidef :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram_lower_posSemidef hG hq, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceGram_upper_posSemidef hG hq⟩

theorem complete_scaled_source (S : ℝ) (hs : 0 ≤ S) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast (Equiv.refl (Fin 3)) Y) (a : Fin 96) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight S) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude S) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource (Equiv.refl (Fin 3)) S 0 c d Y
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack_actual S hs c d Y hY a

/-- No PSD, coefficient identity, chart or ScaledStackBounds premise is supplied. -/
theorem actual_raw_bounds (S : ℝ) (hs : 0 ≤ S) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast (Equiv.refl (Fin 3)) Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare (Equiv.refl (Fin 3)) S 0 c d Y ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare (Equiv.refl (Fin 3)) S 0 c d Y ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  simpa only [one_mul] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hs c d Y hY

theorem actual_normalized_source_mass (S : ℝ) (hs : 0 ≤ S) (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) S 0 X ≤
      (1/2 : ℝ) * ∑ k : Fin 6,
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S 0) k X) := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_eq_normalized_source]
  exact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_plainEnergy_bounds S hs X).1

theorem arbitrary_probability_clock_bounds (β S : ℝ) (hs : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) S 0 X ≤
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X ≤
        (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) S 0 X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_bounds β S hs μ X

theorem beta_zero_clock_bound (S : ℝ) (hs : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) 0 S 0 μ X ≤
      (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass (Equiv.refl (Fin 3)) S 0 X :=
  (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_bounds 0 S hs μ X).2

theorem arbitrary_probability_clock_comparison (β S : ℝ) (hs : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 ν X ≤
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_comparison β S hs μ ν X

theorem actual_gibbs_kernel (β S : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
          (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0)) β) :=
  collision_clockEnergy_kernel_actual β S hβ hs μ X

theorem scalar_endpoint_stack : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack 1 1 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerStack := by
  norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.literalFaceStack, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.polynomialStack]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionCoefficientTables.faceBase_add_up_add_down_eq_cornerStack

theorem scalar_endpoint_bounds :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds (Equiv.refl (Fin 3)) 0 0 1 34 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds 0 (by norm_num)


theorem first_population_column (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnOne σ S 0 k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 1 + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.columnOne_collision_face σ S k

theorem second_population_column (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.columnTwo σ S 0 k =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 1 2 + (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain S : ℂ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) 0 2 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.columnTwo_collision_face σ S k

theorem actual_physical_time_average (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
        β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
      34 * (∫ t : ℝ,
        physicalDllTimePlainEnergy
          (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
          (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
          β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) :=
  collision_physicalTimeAverage_comparison β S hβ hS μ ν X

#print axioms first_population_column
#print axioms second_population_column
#print axioms actual_physical_time_average

#print axioms all_orders_source_identity
#print axioms exact_cube_face
#print axioms every_complex_residual_on_rectangle
#print axioms complete_scaled_source
#print axioms actual_raw_bounds
#print axioms actual_normalized_source_mass
#print axioms arbitrary_probability_clock_bounds
#print axioms beta_zero_clock_bound
#print axioms arbitrary_probability_clock_comparison
#print axioms actual_gibbs_kernel
#print axioms scalar_endpoint_stack
#print axioms scalar_endpoint_bounds

end QuantumAlgorithmResearchTests.GibbsThreeLevelHighCollisionFaceRegression

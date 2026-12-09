import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201LowFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-! Independent consumers of the actual order201 low-cluster collision-face certificate. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain ThreeLevelWordDual
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric ThreeLevelOrder201LowFace
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein ThreeLevelPhysicalBridge
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelOrder201LowFaceRegression

set_option autoImplicit false
set_option warningAsError true



theorem every_complex_residual_on_rectangle {G q : ℝ}
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram G q - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric).PosSemidef ∧
      ((34 : ℝ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.cornerMetric - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram G q).PosSemidef :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram_lower_posSemidef hG hq, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceGram_upper_posSemidef hG hq⟩

theorem complete_scaled_source (s : ℝ) (hs : 0 ≤ s) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 Y) (a : Fin 96) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceStack (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.compactAmplitude s) *ᵥ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates c d Y) a =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.scaledSource Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s c d Y
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.literalFaceStack_actual s hs c d Y hY a

/-- No PSD, coefficient identity, chart or ScaledStackBounds premise is supplied. -/
theorem actual_raw_bounds (s : ℝ) (hs : 0 ≤ s) (c d : ℂ)
    (Y : Operator 4) (hY : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.IsFast Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 Y) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s c d Y ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s c d Y ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.coordinateMass c d Y := by
  simpa only [one_mul] using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs c d Y hY

theorem actual_normalized_source_mass (s : ℝ) (hs : 0 ≤ s) (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s X ≤
      (1/2 : ℝ) * ∑ k : Fin 6,
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies 0 s) k X) := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy_eq_normalized_source]
  exact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_plainEnergy_bounds s hs X).1

theorem arbitrary_probability_clock_bounds (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    (1/12 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s X ≤
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X ≤
        (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_clockEnergy_bounds β s hs μ X

theorem beta_zero_clock_bound (s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 0 s μ X ≤
      (17/6 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 s X :=
  (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_clockEnergy_bounds 0 s hs μ X).2

theorem arbitrary_probability_clock_comparison (β s : ℝ) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s ν X ≤
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_clockEnergy_comparison β s hs μ ν X

theorem actual_gibbs_kernel (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs
          (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
          (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s)) β) :=
  collision_clockEnergy_kernel_actual β s hβ hs μ X


theorem scalar_endpoint_bounds :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 0 1 34 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds 0 (by norm_num)




theorem actual_physical_time_average (β s : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ,
      physicalDllTimePlainEnergy
        (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
        β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
      34 * (∫ t : ℝ,
        physicalDllTimePlainEnergy
          (spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
          (spectralHamiltonian_isHermitian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
          β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) :=
  collision_physicalTimeAverage_comparison β s hβ hS μ ν X



#print axioms every_complex_residual_on_rectangle
#print axioms complete_scaled_source
#print axioms actual_raw_bounds
#print axioms actual_normalized_source_mass
#print axioms arbitrary_probability_clock_bounds
#print axioms beta_zero_clock_bound
#print axioms arbitrary_probability_clock_comparison
#print axioms actual_gibbs_kernel
#print axioms scalar_endpoint_bounds
#print axioms actual_physical_time_average

end QuantumAlgorithmResearchTests.GibbsThreeLevelOrder201LowFaceRegression

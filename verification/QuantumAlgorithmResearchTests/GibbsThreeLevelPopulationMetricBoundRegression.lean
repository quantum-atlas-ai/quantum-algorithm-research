import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationMetricBoundRegression
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh ThreeLevelPopulationMetricBound ThreeLevelPhysicalRayleighGap
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem actual_hilbert_schmidt_center_contraction (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ E)) ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_center_le σ E X

theorem exact_original_population_seed_norm (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s : ℝ) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ) =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank (σ 1) : ℝ)*Complex.normSq c +
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projectorRank (σ 2) : ℝ)*Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.halfAmplitude s*c+d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_seedCombination σ s c d

theorem original_population_metric_five (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s : ℝ) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ) ≤
      5*(Complex.normSq c+Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_seedCombination_le_five σ s hs c d

theorem actual_centered_population_metric_five (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne σ s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo σ)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s))) ≤ 5*(Complex.normSq c+Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.hsSquare_centered_seedCombination_le_five σ S s hs c d

theorem intrinsic_population_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hs : 0 ≤ s) :
    min (Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)) (Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s))/5 ≤
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.populationMinimum_lower_explicit σ S s hs

theorem explicit_scale_strictly_positive (S s : ℝ) :
    0 < min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_pos S s

theorem exact_amplitude_squared (x : ℝ) :
    Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude x) = Real.exp (-x^2/4+x/2) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.smallAmplitude_normSq x

theorem full_complex_invariant_mass_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (hs : 0 ≤ s)
    (X : Operator 4) (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/5)*Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.invariantMass_lower_explicit σ S s hs X ho

theorem generic_plain_explicit_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s B : ℝ) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B) :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.plainGap_lower_explicit σ S s B hs hcert

theorem generic_probability_clock_explicit_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit σ β S s B hs hcert μ

theorem zero_beta_spectral_clock_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s B : ℝ)
    (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit σ 0 S s B hs hcert μ

theorem original_physical_plain_explicit_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B) :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
      physicalPlainGap σ β S s := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact physicalPlainGap_lower_explicit σ β S s B hβ hs hcert

theorem original_physical_clock_explicit_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
      physicalClockGap σ β S s μ := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact physicalClockGap_lower_explicit σ β S s B hβ hs hcert μ

theorem low_collision_gap_floor (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale 0 s/60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit _ β 0 s 34 hs
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ

theorem high_collision_gap_floor (β S : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S 0/60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.clockGap_lower_explicit _ β S 0 34 (by norm_num)
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ

#print axioms actual_hilbert_schmidt_center_contraction
#print axioms exact_original_population_seed_norm
#print axioms original_population_metric_five
#print axioms actual_centered_population_metric_five
#print axioms intrinsic_population_floor
#print axioms explicit_scale_strictly_positive
#print axioms exact_amplitude_squared
#print axioms full_complex_invariant_mass_floor
#print axioms generic_plain_explicit_floor
#print axioms generic_probability_clock_explicit_floor
#print axioms zero_beta_spectral_clock_floor
#print axioms original_physical_plain_explicit_floor
#print axioms original_physical_clock_explicit_floor
#print axioms low_collision_gap_floor
#print axioms high_collision_gap_floor
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationMetricBoundRegression

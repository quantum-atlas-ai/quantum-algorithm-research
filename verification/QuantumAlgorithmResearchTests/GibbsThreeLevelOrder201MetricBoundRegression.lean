import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201MetricBound
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelOrder201MetricBoundRegression
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
open ThreeLevelPhysicalRayleighGap ThreeLevelPopulationMetricBound Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem exact_order201_seed_norm (s : ℝ) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201) =
      2*Complex.normSq c+Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.halfAmplitude s*c+d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.hsSquare_seedCombination_order201 s c d

theorem original_complex_seed_metric (s : ℝ) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201) ≤
      (7/2 : ℝ)*(Complex.normSq c+Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.hsSquare_seedCombination_le_seven_halves s hs c d

theorem actual_gibbs_centered_seed_metric (S s : ℝ) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.orthogonalCenter (c • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedOne Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 s+d • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.seedTwo Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s))) ≤
      (7/2 : ℝ)*(Complex.normSq c+Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.hsSquare_centered_seedCombination_le_seven_halves S s hs c d

theorem actual_population_metric (S s : ℝ) (hs : 0 ≤ s) (X : Operator 4)
    (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 X = 0)
    (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X ≤ (7/2 : ℝ)*(Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.firstCoordinate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S X)+
      Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.secondCoordinate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 s X)) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.population_hsSquare_le_seven_halves S s hs X hf ho

theorem intrinsic_population_floor (S s : ℝ) (hs : 0 ≤ s) :
    min (Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude S)) (Complex.normSq (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.smallAmplitude s))*2/7 ≤
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.populationMinimum_lower_explicit S s hs

theorem full_complex_mass_floor (S s : ℝ) (hs : 0 ≤ s) (X : Operator 4)
    (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s*2/7)*Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.invariantMass_lower_explicit S s hs X ho

theorem original_plain_floor (S s B : ℝ) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1/42 ≤
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.plainGap_lower_explicit S s B hs hcert

theorem arbitrary_probability_clock_floor (β S s B : ℝ) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/42 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.clockGap_lower_explicit β S s B hs hcert μ

theorem zero_beta_spectral_floor (S s B : ℝ) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/42 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 0 S s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201MetricBound.clockGap_lower_explicit 0 S s B hs hcert μ

theorem original_physical_plain_floor (β S s B : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/42 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s :=
  ThreeLevelOrder201MetricBound.physicalPlainGap_lower_explicit β S s B hβ hs hcert

theorem original_physical_probability_clock_floor (β S s B : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 S s 1 B) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s/42 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S s μ :=
  ThreeLevelOrder201MetricBound.physicalClockGap_lower_explicit β S s B hβ hs hcert μ

#print axioms exact_order201_seed_norm
#print axioms original_complex_seed_metric
#print axioms actual_gibbs_centered_seed_metric
#print axioms actual_population_metric
#print axioms intrinsic_population_floor
#print axioms full_complex_mass_floor
#print axioms original_plain_floor
#print axioms arbitrary_probability_clock_floor
#print axioms zero_beta_spectral_floor
#print axioms original_physical_plain_floor
#print axioms original_physical_probability_clock_floor
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelOrder201MetricBoundRegression

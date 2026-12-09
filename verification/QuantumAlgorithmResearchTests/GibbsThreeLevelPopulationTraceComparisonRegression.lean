import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap


open Qatlib.Foundations.PureStateMath
open Matrix MeasureTheory

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationTraceComparisonRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem attained_population_trial (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s C : ℝ)
    (hp : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_le_scaled_populationMinimum σ β S s C hp μ

theorem normalized_trial_and_trace (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s C : ℝ)
    (hβ : β ≠ 0)
    (hp : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ min (C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s) (16/15) :=
  (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_le_min_population_trace σ β S s C hp μ) hβ

theorem parameterized_all_beta_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B C : ℝ) (hC : 0 ≤ C)
    (hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (hp : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ max (12*C) (64/5) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_comparison σ β S s B C hC hc hp μ

theorem factor_for_normalized_population_one (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (hp : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ (64/5 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_comparison_sixty_four_fifths σ β S s B hc hp μ

theorem arbitrary_two_probability_clocks (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B C : ℝ) (hC : 0 ≤ C)
    (hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (hp : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ C * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤ max (12*C) (64/5) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_pairwise_comparison σ β S s B C hC hc hp μ ν

theorem previous_coefficient_recovers_twenty : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor (5/3) = 20 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor_five_thirds

theorem improved_coefficient_recovers_sixty_four_fifths : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor 1 = 64/5 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor_one

#print axioms attained_population_trial
#print axioms normalized_trial_and_trace
#print axioms parameterized_all_beta_comparison
#print axioms factor_for_normalized_population_one
#print axioms arbitrary_two_probability_clocks
#print axioms previous_coefficient_recovers_twenty
#print axioms improved_coefficient_recovers_sixty_four_fifths

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationTraceComparisonRegression

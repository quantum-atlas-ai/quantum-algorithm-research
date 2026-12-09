import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionCoverage
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionCoverageRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelPhysicalRayleighGap
open ThreeLevelCollisionRelabeling Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201 Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120
open ThreeLevelCollisionCoverage ThreeLevelPhysicalCollisionTransport

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem all_six_actual_orders (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) :
    σ = Equiv.refl (Fin 3) ∨ σ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 ∨ σ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 ∨
      σ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 ∨ σ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 ∨ σ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ

theorem all_low_faces_uniform_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-s^2/4+s/2)) 1 / 60 ≤ physicalPlainGap σ β 0 s ∧
      physicalPlainGap σ β 0 s ≤ physicalClockGap σ β 0 s μ ∧
      physicalClockGap σ β 0 s μ ≤ min (20 * physicalPlainGap σ β 0 s) (16/15) :=
  low_physical_gap_interval σ β s hβ hs μ

theorem all_high_faces_uniform_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-S^2/4+S/2)) 1 / 60 ≤ physicalPlainGap σ β S 0 ∧
      physicalPlainGap σ β S 0 ≤ physicalClockGap σ β S 0 μ ∧
      physicalClockGap σ β S 0 μ ≤ min (20 * physicalPlainGap σ β S 0) (16/15) :=
  high_physical_gap_interval σ β S hβ hS μ

theorem original_two_spacing_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
        physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (20 * physicalPlainGap σ β S s) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp] using
    physical_gap_interval σ β S s hβ hS hs hc μ

theorem all_probability_clocks_positive (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalClockGap σ β S s μ :=
  physical_clock_gap_pos σ β S s hβ hS hs hc μ

theorem all_probability_clock_pairs (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ 20 * physicalClockGap σ β S s μ :=
  physical_pairwise_gap_comparison σ β S s hβ hS hs hc μ ν

theorem finite_clocks_have_actual_minimizers (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalClockGap σ β S s μ = physicalClockEnergy σ β S s μ X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalClockEnergy σ β S s μ X ≤ physicalClockEnergy σ β S s μ Y :=
  physical_clock_gap_attained σ β S s hβ hS hs hc μ

theorem full_complex_forms_keep_thirty_four (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    physicalClockEnergy σ β S s ν X ≤ 34 * physicalClockEnergy σ β S s μ X :=
  physical_energy_comparison σ β S s hβ hS hs hc μ ν X

theorem normalized_gibbs_root_is_exact_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔ ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s :=
  physical_kernel σ β S s hβ hS hs hc μ X

theorem scalar_intersection_is_included (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (1/60 : ℝ) ≤ physicalPlainGap σ β 0 0 ∧
      physicalPlainGap σ β 0 0 ≤ physicalClockGap σ β 0 0 μ ∧
      physicalClockGap σ β 0 0 μ ≤ min (20 * physicalPlainGap σ β 0 0) (16/15) := by
  simpa [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor] using
    low_physical_gap_interval σ β 0 hβ (by norm_num) μ

theorem low_label_swap_preserves_actual_unit_sphere (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    physicalUnitInputs (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s = physicalUnitInputs σ β 0 s :=
  physicalUnitInputs_lowSwap σ β s

theorem high_label_swap_preserves_actual_clock_energy (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ)
    (μ : Measure ℝ) (X : Operator 4) :
    physicalClockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ X = physicalClockEnergy σ β S 0 μ X :=
  physicalClockEnergy_highSwap σ β S μ X

theorem actual_attainment_transports_with_low_swap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (μ : Measure ℝ) :
    PhysicalClockMinimumAttained (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ ↔
      PhysicalClockMinimumAttained σ β 0 s μ :=
  physicalClockMinimumAttained_lowSwap σ β s μ

theorem spectral_interval_includes_beta_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤
        min (20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s) (16/15) :=
  spectral_gap_interval σ β S s hS hs hc μ

theorem spectral_clock_pairs_include_beta_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤
      20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  spectral_pairwise_gap_comparison σ β S s hS hs hc μ ν

#print axioms spectral_interval_includes_beta_zero
#print axioms spectral_clock_pairs_include_beta_zero
#print axioms all_six_actual_orders
#print axioms all_low_faces_uniform_interval
#print axioms all_high_faces_uniform_interval
#print axioms original_two_spacing_interval
#print axioms all_probability_clocks_positive
#print axioms all_probability_clock_pairs
#print axioms finite_clocks_have_actual_minimizers
#print axioms full_complex_forms_keep_thirty_four
#print axioms normalized_gibbs_root_is_exact_kernel
#print axioms scalar_intersection_is_included
#print axioms low_label_swap_preserves_actual_unit_sphere
#print axioms high_label_swap_preserves_actual_clock_energy
#print axioms actual_attainment_transports_with_low_swap

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionCoverageRegression

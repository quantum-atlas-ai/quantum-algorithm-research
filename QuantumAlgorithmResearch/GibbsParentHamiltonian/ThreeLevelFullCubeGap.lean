import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePopulation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeFiniteReduction
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
# Conditional full-cube gap factor twenty

The population trial bound is proved for every physical nonnegative pair of
spacings in ThreeLevelFullCubePopulation. Only the explicitly constructed
finite lower and upper residual PSD families remain as quantitative inputs.
The full source form comparison retains factor34; the sharper factor20 here
concerns Rayleigh minima and uses the actual population trial space.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGap
open ThreeLevelInvariant
open ThreeLevelPhysicalRayleighGap ThreeLevelPopulationMetricBound
open ThreeLevelFullCubeCertificate ThreeLevelFullCubeFiniteReduction
open ThreeLevelFullCubePopulation

set_option autoImplicit false
set_option warningAsError true
noncomputable section

/-- The spectral clock parameter includes zero; the spacings are nonnegative. -/
theorem clockGap_comparison_twenty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_comparison
    σ β S s B (5/3) (by norm_num) hcert
    (fun X hf => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_energy_le_five_thirds σ S s hS hs X hf) μ
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor_five_thirds] using h

theorem clockGap_pairwise_twenty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.clockGap_pairwise_comparison
    σ β S s B (5/3) (by norm_num) hcert
    (fun X hf => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.population_energy_le_five_thirds σ S s hS hs X hf) μ ν
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison.comparisonFactor_five_thirds] using h

/-- The physical Rayleigh infima use the actual normalized Gibbs complement. -/
theorem physicalGap_interval_twenty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (20 * physicalPlainGap σ β S s) (16/15) := by
  have h := clockGap_comparison_twenty σ β S s B hS hs hcert μ
  rw [← physicalPlainGap_eq σ β S s hβ, ← physicalClockGap_eq σ β S s hβ] at h
  exact ⟨physicalPlainGap_lower_explicit σ β S s B hβ hs hcert, h.2.1,
    le_min h.2.2 (physicalClockGap_le_sixteen_fifteenths σ β S s hβ μ)⟩

theorem physicalClockGap_pairwise_twenty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ 20 * physicalClockGap σ β S s μ := by
  simp only [physicalClockGap_eq σ β S s hβ]
  exact clockGap_pairwise_twenty σ β S s B hS hs hcert μ ν

/-- Canonical finite PSD is the sole quantitative premise. -/
theorem clockGap_comparison_twenty_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  clockGap_comparison_twenty σ β S s 34 hS hs
    (scaledStackBounds_of_finite_PSD σ 1 34 S s hS hs hL hU) μ

theorem clockGap_pairwise_twenty_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  clockGap_pairwise_twenty σ β S s 34 hS hs
    (scaledStackBounds_of_finite_PSD σ 1 34 S s hS hs hL hU) μ ν

theorem physicalGap_interval_twenty_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (20 * physicalPlainGap σ β S s) (16/15) :=
  physicalGap_interval_twenty σ β S s 34 hβ hS hs
    (scaledStackBounds_of_finite_PSD σ 1 34 S s hS hs hL hU) μ

theorem physicalClockGap_pairwise_twenty_of_finite_PSD (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ 20 * physicalClockGap σ β S s μ :=
  physicalClockGap_pairwise_twenty σ β S s 34 hβ hS hs
    (scaledStackBounds_of_finite_PSD σ 1 34 S s hS hs hL hU) μ ν

#print axioms clockGap_comparison_twenty
#print axioms clockGap_pairwise_twenty
#print axioms physicalGap_interval_twenty
#print axioms physicalClockGap_pairwise_twenty
#print axioms clockGap_comparison_twenty_of_finite_PSD
#print axioms clockGap_pairwise_twenty_of_finite_PSD
#print axioms physicalGap_interval_twenty_of_finite_PSD
#print axioms physicalClockGap_pairwise_twenty_of_finite_PSD

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGap

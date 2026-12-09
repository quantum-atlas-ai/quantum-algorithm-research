import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-! Consumers preserve the actual physical Gibbs complement, arbitrary
probability clocks, the zero spectral beta boundary, negative physical beta,
and the distinction between a full-form factor34 and gap factor20. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeGapRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open ThreeLevelPhysicalRayleighGap ThreeLevelPopulationMetricBound
open ThreeLevelFullCubeFiniteReduction ThreeLevelFullCubeGap

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem full_form_and_gap_constants (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  ⟨clockEnergy_comparison_of_finite_PSD σ β S s hS hs hL hU μ ν X,
    clockGap_pairwise_twenty_of_finite_PSD σ β S s hS hs hL hU μ ν⟩

theorem zero_spectral_beta (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  clockGap_comparison_twenty_of_finite_PSD σ 0 S s hS hs hL hU μ

/-- A physical negative beta is allowed; its nonzero premise is discharged. -/
theorem negative_physical_beta (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ (-1) S s ∧
      physicalPlainGap σ (-1) S s ≤ physicalClockGap σ (-1) S s μ ∧
      physicalClockGap σ (-1) S s μ ≤
        min (20 * physicalPlainGap σ (-1) S s) (16/15) :=
  physicalGap_interval_twenty_of_finite_PSD σ (-1) S s (by norm_num)
    hS hs hL hU μ

theorem physical_exponential_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (min (Real.exp (-S^2/4+S/2)) (Real.exp (-s^2/4+s/2))) 1 / 60 ≤
      physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (20 * physicalPlainGap σ β S s) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_eq_exp] using
    physicalGap_interval_twenty_of_finite_PSD σ β S s hβ hS hs hL hU μ

theorem physical_gap_and_actual_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hL : ∀ i, (lowerCoefficient σ 1 i).PosSemidef)
    (hU : ∀ i, (upperCoefficient σ 34 i).PosSemidef)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    physicalClockGap σ β S s ν ≤ 20 * physicalClockGap σ β S s μ ∧
      (physicalClockEnergy σ β S s μ X = 0 ↔
        ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s) :=
  ⟨physicalClockGap_pairwise_twenty_of_finite_PSD σ β S s hβ hS hs hL hU μ ν,
    physical_kernel_of_finite_PSD σ β S s hβ hS hs hL hU μ X⟩

#print axioms full_form_and_gap_constants
#print axioms zero_spectral_beta
#print axioms negative_physical_beta
#print axioms physical_exponential_floor
#print axioms physical_gap_and_actual_kernel

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelFullCubeGapRegression

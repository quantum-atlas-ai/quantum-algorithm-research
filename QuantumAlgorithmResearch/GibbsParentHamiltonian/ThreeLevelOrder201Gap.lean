import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201LowFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201PopulationBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201MetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap


/-!
# Stronger physical collision gap intervals for order201

The two actual full source certificates and the population energy bound are
discharged internally. The complete quadratic forms retain factor34, while
the attained population trial gives probability-clock Rayleigh gap factor64/5.
The order-specific Hilbert--Schmidt metric supplies a positive1/42 floor.
The two degenerate label exchanges cover two additional ordered faces, using
only equality of the actual Hamiltonian, not equality of coordinate metrics.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201Gap
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelInvariant
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockRayleighAttainment
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling
open ThreeLevelPhysicalRayleighGap
open ThreeLevelPopulationMetricBound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section

theorem low_face_physical_gap_interval (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor s ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ ≤
        min ((64/5 : ℝ) * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s) (16/15) := by
  rw [physicalPlainGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.low_face_gap_comparison β s hs μ
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.low_face_plain_gap_lower s hs, h.2.1,
    le_min h.2.2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β 0 s μ)⟩

theorem low_face_physical_pairwise_gap (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s ν ≤
      (64/5 : ℝ) * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ := by
  rw [physicalClockGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.low_face_pairwise_gap_comparison β s hs μ ν

theorem low_face_physical_clock_gap_attained (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ X ≤
            physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s μ Y :=
  physicalClockGap_attained _ β 0 s 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs) μ

theorem high_face_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor S ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ ≤
        min ((64/5 : ℝ) * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0) (16/15) := by
  rw [physicalPlainGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.high_face_gap_comparison β S hS μ
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.high_face_plain_gap_lower S hS, h.2.1,
    le_min h.2.2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β S 0 μ)⟩

theorem high_face_physical_pairwise_gap (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 ν ≤
      (64/5 : ℝ) * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ := by
  rw [physicalClockGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.high_face_pairwise_gap_comparison β S hS μ ν

theorem high_face_physical_clock_gap_attained (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ X ≤
            physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 μ Y :=
  physicalClockGap_attained _ β S 0 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.collision_scaledStackBounds S hS) μ

theorem order021_low_physical_gap_interval (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor s ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s μ ≤
        min ((64/5 : ℝ) * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s) (16/15) := by
  have h := low_face_physical_gap_interval β s hβ hs μ
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201, ThreeLevelCollisionGap.physicalPlainGap_lowSwap,
    ThreeLevelCollisionGap.physicalClockGap_lowSwap] using h

theorem order210_high_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor S ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 μ ≤
        min ((64/5 : ℝ) * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210, ThreeLevelCollisionGap.physicalPlainGap_highSwap,
    ThreeLevelCollisionGap.physicalClockGap_highSwap] using
    high_face_physical_gap_interval β S hβ hS μ

theorem order021_low_physical_pairwise_gap (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s ν ≤
      (64/5 : ℝ) * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β 0 s μ := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201, ThreeLevelCollisionGap.physicalClockGap_lowSwap] using
    low_face_physical_pairwise_gap β s hβ hs μ ν

theorem order210_high_physical_pairwise_gap (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 ν ≤
      (64/5 : ℝ) * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β S 0 μ := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210, ThreeLevelCollisionGap.physicalClockGap_highSwap] using
    high_face_physical_pairwise_gap β S hβ hS μ ν

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor_small_spacing
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.low_face_gap_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.high_face_gap_comparison
#print axioms low_face_physical_gap_interval
#print axioms high_face_physical_gap_interval
#print axioms order021_low_physical_gap_interval
#print axioms order210_high_physical_gap_interval
#print axioms low_face_physical_clock_gap_attained
#print axioms high_face_physical_clock_gap_attained

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201Gap

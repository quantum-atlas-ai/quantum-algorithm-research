import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120LowFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationTraceComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrderCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap


/-!
# Actual order120 collision gaps and the two remaining physical splits

The complete low-face degree(6,3) and high-face degree(4,2) certificates are
discharged internally, together with the actual population energy estimate.
The resulting physical intervals have factor20 and explicit floor1/60.
Equal-Hamiltonian label swaps cover low210 and high102 without assuming
equality of their original population coordinates or mass matrices.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120Gap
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
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s) (16/15) := by
  rw [physicalPlainGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_gap_comparison β s hs μ
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_plain_gap_lower s hs, h.2.1,
    le_min h.2.2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β 0 s μ)⟩

theorem low_face_physical_pairwise_gap (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ν ≤
      20 * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ := by
  rw [physicalClockGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_pairwise_gap_comparison β s hs μ ν

theorem low_face_physical_clock_gap_attained (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ≤
            physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ Y :=
  physicalClockGap_attained _ β 0 s 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ

theorem high_face_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0) (16/15) := by
  rw [physicalPlainGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_gap_comparison β S hS μ
  exact ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_plain_gap_lower S hS, h.2.1,
    le_min h.2.2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β S 0 μ)⟩

theorem high_face_physical_pairwise_gap (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ν ≤
      20 * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ := by
  rw [physicalClockGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_pairwise_gap_comparison β S hS μ ν

theorem high_face_physical_clock_gap_attained (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ≤
            physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ Y :=
  physicalClockGap_attained _ β S 0 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hS) μ

theorem order210_low_physical_gap_interval (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s) (16/15) := by
  simpa only [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap, ThreeLevelCollisionGap.physicalPlainGap_lowSwap,
    ThreeLevelCollisionGap.physicalClockGap_lowSwap] using
    low_face_physical_gap_interval β s hβ hs μ

theorem order102_high_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120, ThreeLevelCollisionGap.physicalPlainGap_highSwap,
    ThreeLevelCollisionGap.physicalClockGap_highSwap] using
    high_face_physical_gap_interval β S hβ hS μ

theorem order210_low_physical_pairwise_gap (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s ν ≤ 20 * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s μ := by
  simpa only [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap, ThreeLevelCollisionGap.physicalClockGap_lowSwap] using
    low_face_physical_pairwise_gap β s hβ hs μ ν

theorem order102_high_physical_pairwise_gap (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 ν ≤ 20 * physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 μ := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120, ThreeLevelCollisionGap.physicalClockGap_highSwap] using
    high_face_physical_pairwise_gap β S hβ hS μ ν

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_gap_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_pairwise_gap_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_plain_gap_lower
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_clock_gap_lower
#print axioms low_face_physical_gap_interval
#print axioms low_face_physical_pairwise_gap
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_clock_gap_attained
#print axioms low_face_physical_clock_gap_attained
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_gap_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_pairwise_gap_comparison
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_plain_gap_lower
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_clock_gap_lower
#print axioms high_face_physical_gap_interval
#print axioms high_face_physical_pairwise_gap
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_clock_gap_attained
#print axioms high_face_physical_clock_gap_attained
#print axioms order210_low_physical_gap_interval
#print axioms order102_high_physical_gap_interval
#print axioms order210_low_physical_pairwise_gap
#print axioms order102_high_physical_pairwise_gap

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120Gap

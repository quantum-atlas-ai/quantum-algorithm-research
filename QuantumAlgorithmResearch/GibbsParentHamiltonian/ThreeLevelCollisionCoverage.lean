import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder201Gap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120Gap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalCollisionTransport
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrderCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound


/-!
# Every collision face of the fixed three-projector family

All six projector orders and both zero-spacing faces are covered by actual
Hamiltonian relabeling of six kernel-certified representatives. The final
statements keep arbitrary complex inputs, the original six normalized Pauli
sources, arbitrary probability clocks, and all finite-measure minimizers.
This closes the collision boundary, not the five-variable interior.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionCoverage
open ThreeLevelInvariant ThreeLevelPhysicalRayleighGap
open ThreeLevelCollisionRelabeling
open ThreeLevelPopulationMetricBound ThreeLevelPhysicalCollisionTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
noncomputable section

theorem collisionGapFloor_le_order201GapFloor (x : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor x := by
  have h : 0 ≤ min (Real.exp (-x^2/4+x/2)) 1 :=
    le_min (Real.exp_pos _).le zero_le_one
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor
  linarith

private theorem weaken_order201_interval (x a d : ℝ)
    (h : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor x ≤ a ∧ a ≤ d ∧
      d ≤ min ((64/5 : ℝ)*a) (16/15)) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ a ∧ a ≤ d ∧
      d ≤ min (20*a) (16/15) := by
  have ha : 0 ≤ a := (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap.order201GapFloor_pos x).le.trans h.1
  refine ⟨(collisionGapFloor_le_order201GapFloor x).trans h.1, h.2.1,
    h.2.2.trans (min_le_min ?_ le_rfl)⟩
  nlinarith

theorem low_physical_gap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalPlainGap σ β 0 s ∧
      physicalPlainGap σ β 0 s ≤ physicalClockGap σ β 0 s μ ∧
      physicalClockGap σ β 0 s μ ≤ min (20 * physicalPlainGap σ β 0 s) (16/15) := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThreeLevelCollisionGap.low_face_physical_gap_interval β s hβ hs μ
  · exact ThreeLevelCollisionGap.order102_physical_gap_interval β s hβ hs μ
  · exact weaken_order201_interval s _ _
      (ThreeLevelOrder201Gap.order021_low_physical_gap_interval β s hβ hs μ)
  · exact weaken_order201_interval s _ _
      (ThreeLevelOrder201Gap.low_face_physical_gap_interval β s hβ hs μ)
  · exact ThreeLevelOrder120Gap.low_face_physical_gap_interval β s hβ hs μ
  · exact ThreeLevelOrder120Gap.order210_low_physical_gap_interval β s hβ hs μ

theorem high_physical_gap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalPlainGap σ β S 0 ∧
      physicalPlainGap σ β S 0 ≤ physicalClockGap σ β S 0 μ ∧
      physicalClockGap σ β S 0 μ ≤ min (20 * physicalPlainGap σ β S 0) (16/15) := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThreeLevelCollisionGap.high_face_physical_gap_interval β S hβ hS μ
  · exact ThreeLevelOrder120Gap.order102_high_physical_gap_interval β S hβ hS μ
  · exact ThreeLevelCollisionGap.order021_physical_gap_interval β S hβ hS μ
  · exact weaken_order201_interval S _ _
      (ThreeLevelOrder201Gap.high_face_physical_gap_interval β S hβ hS μ)
  · exact ThreeLevelOrder120Gap.high_face_physical_gap_interval β S hβ hS μ
  · exact weaken_order201_interval S _ _
      (ThreeLevelOrder201Gap.order210_high_physical_gap_interval β S hβ hS μ)

/-- All twelve ordered collision faces, including the scalar intersection. -/
theorem physical_gap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ min (20 * physicalPlainGap σ β S s) (16/15) := by
  rcases hc with hz | hz
  · subst S
    rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_eq_low]
    exact low_physical_gap_interval σ β s hβ hs μ
  · subst s
    rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_eq_high]
    exact high_physical_gap_interval σ β S hβ hS μ

/-- The plain spectral gap is independent of the chosen nonzero physical beta. -/
theorem plain_gap_lower (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := by
  have h := (physical_gap_interval σ 1 S s (by norm_num) hS hs hc (Measure.dirac 0)).1
  simpa only [physicalPlainGap_eq σ 1 S s (by norm_num)] using h

/-- The spectral convention includes beta zero, where clock and plain energies agree. -/
theorem spectral_gap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale S s / 60 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤
        min (20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s) (16/15) := by
  by_cases hβ : β = 0
  · subst β
    rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.spectral_clockGap_zero_beta]
    have hlo := plain_gap_lower σ S s hS hs hc
    have hp : 0 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
      (div_pos (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_pos S s) (by norm_num)).le.trans hlo
    refine ⟨hlo, le_rfl, le_min ?_ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap_le_sixteen_fifteenths σ S s)⟩
    nlinarith
  · simpa only [physicalPlainGap_eq σ β S s hβ, physicalClockGap_eq σ β S s hβ] using
      physical_gap_interval σ β S s hβ hS hs hc μ

theorem spectral_pairwise_gap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s ν ≤
      20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ := by
  have hm := spectral_gap_interval σ β S s hS hs hc μ
  have hn := spectral_gap_interval σ β S s hS hs hc ν
  exact (hn.2.2.trans (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left hm.2.1 (by norm_num))

theorem physical_clock_gap_pos (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalClockGap σ β S s μ := by
  have h := physical_gap_interval σ β S s hβ hS hs hc μ
  exact (div_pos (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationMetricBound.gapScale_pos S s) (by norm_num)).trans_le (h.1.trans h.2.1)

theorem physical_pairwise_gap_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ 20 * physicalClockGap σ β S s μ := by
  have hm := physical_gap_interval σ β S s hβ hS hs hc μ
  have hn := physical_gap_interval σ β S s hβ hS hs hc ν
  exact (hn.2.2.trans (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left hm.2.1 (by norm_num))

theorem low_physical_clock_gap_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    PhysicalClockMinimumAttained σ β 0 s μ := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThreeLevelCollisionGap.low_face_physical_clock_gap_attained β s hβ hs μ
  · exact (physicalClockMinimumAttained_lowSwap _ β s μ).2
      (ThreeLevelCollisionGap.low_face_physical_clock_gap_attained β s hβ hs μ)
  · exact (physicalClockMinimumAttained_lowSwap _ β s μ).1
      (ThreeLevelOrder201Gap.low_face_physical_clock_gap_attained β s hβ hs μ)
  · exact ThreeLevelOrder201Gap.low_face_physical_clock_gap_attained β s hβ hs μ
  · exact ThreeLevelOrder120Gap.low_face_physical_clock_gap_attained β s hβ hs μ
  · rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap]
    exact (physicalClockMinimumAttained_lowSwap _ β s μ).2
      (ThreeLevelOrder120Gap.low_face_physical_clock_gap_attained β s hβ hs μ)

theorem high_physical_clock_gap_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    PhysicalClockMinimumAttained σ β S 0 μ := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThreeLevelCollisionGap.high_face_physical_clock_gap_attained β S hβ hS μ
  · exact (physicalClockMinimumAttained_highSwap _ β S μ).1
      (ThreeLevelOrder120Gap.high_face_physical_clock_gap_attained β S hβ hS μ)
  · exact (physicalClockMinimumAttained_highSwap _ β S μ).2
      (ThreeLevelCollisionGap.high_face_physical_clock_gap_attained β S hβ hS μ)
  · exact ThreeLevelOrder201Gap.high_face_physical_clock_gap_attained β S hβ hS μ
  · exact ThreeLevelOrder120Gap.high_face_physical_clock_gap_attained β S hβ hS μ
  · exact (physicalClockMinimumAttained_highSwap _ β S μ).2
      (ThreeLevelOrder201Gap.high_face_physical_clock_gap_attained β S hβ hS μ)

/-- Every finite clock has a genuine minimizing complete complex input. -/
theorem physical_clock_gap_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalClockGap σ β S s μ = physicalClockEnergy σ β S s μ X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalClockEnergy σ β S s μ X ≤ physicalClockEnergy σ β S s μ Y := by
  change PhysicalClockMinimumAttained σ β S s μ
  rcases hc with hz | hz
  · subst S
    exact low_physical_clock_gap_attained σ β s hβ hs μ
  · subst s
    exact high_physical_clock_gap_attained σ β S hβ hS μ

private theorem physical_energy_comparison_of_certificate (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    physicalClockEnergy σ β S s ν X ≤ 34 * physicalClockEnergy σ β S s μ X := by
  rw [physicalClockEnergy_eq _ β S s hβ, physicalClockEnergy_eq _ β S s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy_comparison_34 σ β S s hc μ ν X

private theorem physical_kernel_of_certificate (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hβ : β ≠ 0) (hc : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 34)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔ ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s := by
  rw [physicalClockEnergy_eq _ β S s hβ]
  exact clockEnergy_eq_zero_iff_actualGibbs σ β S s 1 34 hβ (by norm_num) hc μ X

theorem low_physical_energy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    physicalClockEnergy σ β 0 s ν X ≤ 34 * physicalClockEnergy σ β 0 s μ X := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact physical_energy_comparison_of_certificate (Equiv.refl (Fin 3)) β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ ν X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalClockEnergy_lowSwap] using
      (physical_energy_comparison_of_certificate (Equiv.refl (Fin 3)) β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ ν X)
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201, physicalClockEnergy_lowSwap] using
      (physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs) μ ν X)
  · exact physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs) μ ν X
  · exact physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ ν X
  · simpa only [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap, physicalClockEnergy_lowSwap] using
      (physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ ν X)

theorem high_physical_energy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    physicalClockEnergy σ β S 0 ν X ≤ 34 * physicalClockEnergy σ β S 0 μ X := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact physical_energy_comparison_of_certificate (Equiv.refl (Fin 3)) β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ ν X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120, physicalClockEnergy_highSwap] using
      (physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hS) μ ν X)
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalClockEnergy_highSwap] using
      (physical_energy_comparison_of_certificate (Equiv.refl (Fin 3)) β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ ν X)
  · exact physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.collision_scaledStackBounds S hS) μ ν X
  · exact physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hS) μ ν X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210, physicalClockEnergy_highSwap] using
      (physical_energy_comparison_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.collision_scaledStackBounds S hS) μ ν X)

theorem physical_energy_comparison (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Operator 4) :
    physicalClockEnergy σ β S s ν X ≤ 34 * physicalClockEnergy σ β S s μ X := by
  rcases hc with hz | hz
  · subst S
    exact low_physical_energy_comparison σ β s hβ hs μ ν X
  · subst s
    exact high_physical_energy_comparison σ β S hβ hS μ ν X

theorem low_physical_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β 0 s μ X = 0 ↔ ∃ c : ℂ, X = c • physicalGibbsRoot σ β 0 s := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact physical_kernel_of_certificate (Equiv.refl (Fin 3)) β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalClockEnergy_lowSwap, physicalGibbsRoot_lowSwap] using
      (physical_kernel_of_certificate (Equiv.refl (Fin 3)) β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ X)
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201, physicalClockEnergy_lowSwap, physicalGibbsRoot_lowSwap] using
      (physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs) μ X)
  · exact physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201LowFace.collision_scaledStackBounds s hs) μ X
  · exact physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ X
  · simpa only [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap, physicalClockEnergy_lowSwap, physicalGibbsRoot_lowSwap] using
      (physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowFace.collision_scaledStackBounds s hs) μ X)

theorem high_physical_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S 0 μ X = 0 ↔ ∃ c : ℂ, X = c • physicalGibbsRoot σ β S 0 := by
  rcases Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact physical_kernel_of_certificate (Equiv.refl (Fin 3)) β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120, physicalClockEnergy_highSwap, physicalGibbsRoot_highSwap] using
      (physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hS) μ X)
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalClockEnergy_highSwap, physicalGibbsRoot_highSwap] using
      (physical_kernel_of_certificate (Equiv.refl (Fin 3)) β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ X)
  · exact physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.collision_scaledStackBounds S hS) μ X
  · exact physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.collision_scaledStackBounds S hS) μ X
  · simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210, physicalClockEnergy_highSwap, physicalGibbsRoot_highSwap] using
      (physical_kernel_of_certificate Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S 0 hβ
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201HighFace.collision_scaledStackBounds S hS) μ X)

theorem physical_kernel (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (hs : 0 ≤ s) (hc : S = 0 ∨ s = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4) :
    physicalClockEnergy σ β S s μ X = 0 ↔ ∃ c : ℂ, X = c • physicalGibbsRoot σ β S s := by
  rcases hc with hz | hz
  · subst S
    exact low_physical_kernel σ β s hβ hs μ X
  · subst s
    exact high_physical_kernel σ β S hβ hS μ X

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionCoverage.permutation_cases
#print axioms collisionGapFloor_le_order201GapFloor
#print axioms low_physical_gap_interval
#print axioms high_physical_gap_interval
#print axioms physical_gap_interval
#print axioms plain_gap_lower
#print axioms spectral_gap_interval
#print axioms spectral_pairwise_gap_comparison
#print axioms physical_clock_gap_pos
#print axioms physical_pairwise_gap_comparison
#print axioms low_physical_clock_gap_attained
#print axioms high_physical_clock_gap_attained
#print axioms physical_clock_gap_attained
#print axioms low_physical_energy_comparison
#print axioms high_physical_energy_comparison
#print axioms physical_energy_comparison
#print axioms low_physical_kernel
#print axioms high_physical_kernel
#print axioms physical_kernel

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionCoverage

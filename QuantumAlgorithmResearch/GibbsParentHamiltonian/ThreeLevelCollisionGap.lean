import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPopulationMetricBound
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionPopulationBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockRayleighAttainment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-!
# Exact full-complex probability-clock gaps on the two collision faces

The normalized energies and the Gibbs-orthogonal Rayleigh infima are the
actual ones. Both finite stack certificates are discharged internally.
The physical thermal interpretation of nonzero dimensionless spacings uses
beta different from zero; the spectral clock definition itself permits zero.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap
open ThreeLevelInvariant
open ThreeLevelPhysicalRayleighGap ThreeLevelCollisionRelabeling
open ThreeLevelPopulationMetricBound
open ThreeLevelClockRayleighAttainment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section

theorem low_face_clock_gap_bounds (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        min (34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 s) (16/15) := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison β s hs μ
  exact ⟨h.1.trans_le h.2.1, le_min h.2.2
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β 0 s μ)⟩

theorem high_face_clock_gap_bounds (β S : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
        min (34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) S 0) (16/15) := by
  have h := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison β S hS μ
  exact ⟨h.1.trans_le h.2.1, le_min h.2.2
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap_le_sixteen_fifteenths _ β S 0 μ)⟩

/-- Equal-energy relabeling preserves the actual unit set and physical infimum,
without transferring the coordinate metric. -/
theorem physicalPlainGap_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    physicalPlainGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s = physicalPlainGap σ β 0 s :=
  physicalPlainGap_eq_of_spectralHamiltonian_eq _ _ β 0 s 0 s
    (spectralHamiltonian_lowSwap σ β s)

theorem physicalClockGap_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (μ : Measure ℝ) :
    physicalClockGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ = physicalClockGap σ β 0 s μ :=
  physicalClockGap_eq_of_spectralHamiltonian_eq _ _ β 0 s 0 s
    (spectralHamiltonian_lowSwap σ β s) μ

theorem physicalPlainGap_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) :
    physicalPlainGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 = physicalPlainGap σ β S 0 :=
  physicalPlainGap_eq_of_spectralHamiltonian_eq _ _ β S 0 S 0
    (spectralHamiltonian_highSwap σ β S)

theorem physicalClockGap_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (μ : Measure ℝ) :
    physicalClockGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ = physicalClockGap σ β S 0 μ :=
  physicalClockGap_eq_of_spectralHamiltonian_eq _ _ β S 0 S 0
    (spectralHamiltonian_highSwap σ β S) μ

theorem low_face_physical_gap_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ≤
        physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        34 * physicalPlainGap (Equiv.refl (Fin 3)) β 0 s := by
  rw [physicalPlainGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison β s hs μ

theorem high_face_physical_gap_comparison (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ≤
        physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
        34 * physicalPlainGap (Equiv.refl (Fin 3)) β S 0 := by
  rw [physicalPlainGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison β S hS μ

theorem order102_physical_gap_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ≤ 34 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalPlainGap_lowSwap, physicalClockGap_lowSwap] using
    low_face_physical_gap_comparison β s hβ hs μ

theorem order021_physical_gap_comparison (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ≤ 34 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalPlainGap_highSwap, physicalClockGap_highSwap] using
    high_face_physical_gap_comparison β S hβ hS μ

#print axioms low_face_physical_gap_comparison
#print axioms high_face_physical_gap_comparison
#print axioms order102_physical_gap_comparison
#print axioms order021_physical_gap_comparison


theorem low_face_physical_clock_gap_lower (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ := by
  rw [physicalClockGap_eq _ β 0 s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_clock_gap_lower β s hs μ

theorem high_face_physical_clock_gap_lower (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ := by
  rw [physicalClockGap_eq _ β S 0 hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_clock_gap_lower β S hS μ

theorem order102_physical_clock_gap_lower (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalClockGap_lowSwap] using
    low_face_physical_clock_gap_lower β s hβ hs μ

theorem order021_physical_clock_gap_lower (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalClockGap_highSwap] using
    high_face_physical_clock_gap_lower β S hβ hS μ

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_small_spacing
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_plain_gap_lower
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_plain_gap_lower
#print axioms order102_physical_clock_gap_lower
#print axioms order021_physical_clock_gap_lower


theorem low_face_physical_gap_twenty (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ≤
        physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        20 * physicalPlainGap (Equiv.refl (Fin 3)) β 0 s := by
  rw [physicalPlainGap_eq _ β 0 s hβ, physicalClockGap_eq _ β 0 s hβ]
  exact (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison_twenty β s hs μ) hβ

theorem high_face_physical_gap_twenty (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ≤
        physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
        20 * physicalPlainGap (Equiv.refl (Fin 3)) β S 0 := by
  rw [physicalPlainGap_eq _ β S 0 hβ, physicalClockGap_eq _ β S 0 hβ]
  exact (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison_twenty β S hS μ) hβ

theorem order102_physical_gap_twenty (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ≤ 20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalPlainGap_lowSwap, physicalClockGap_lowSwap] using
    low_face_physical_gap_twenty β s hβ hs μ

theorem order021_physical_gap_twenty (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ≤ 20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalPlainGap_highSwap, physicalClockGap_highSwap] using
    high_face_physical_gap_twenty β S hβ hS μ

theorem low_face_physical_gap_interval (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ≤
        physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        min (20 * physicalPlainGap (Equiv.refl (Fin 3)) β 0 s) (16/15) := by
  have h := low_face_physical_gap_twenty β s hβ hs μ
  refine ⟨?_, h.2.1, le_min h.2.2 (physicalClockGap_le_sixteen_fifteenths _ β 0 s hβ μ)⟩
  rw [physicalPlainGap_eq _ β 0 s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_plain_gap_lower s hs

theorem high_face_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ≤
        physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
        min (20 * physicalPlainGap (Equiv.refl (Fin 3)) β S 0) (16/15) := by
  have h := high_face_physical_gap_twenty β S hβ hS μ
  refine ⟨?_, h.2.1, le_min h.2.2 (physicalClockGap_le_sixteen_fifteenths _ β S 0 hβ μ)⟩
  rw [physicalPlainGap_eq _ β S 0 hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_plain_gap_lower S hS

theorem order102_physical_gap_interval (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor s ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102, physicalPlainGap_lowSwap, physicalClockGap_lowSwap] using
    low_face_physical_gap_interval β s hβ hs μ

theorem order021_physical_gap_interval (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor S ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0) (16/15) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021, physicalPlainGap_highSwap, physicalClockGap_highSwap] using
    high_face_physical_gap_interval β S hβ hS μ

theorem low_face_physical_clock_gap_attained (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β 0 s,
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β 0 s μ X ∧
        ∀ Y ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β 0 s,
          physicalClockEnergy (Equiv.refl (Fin 3)) β 0 s μ X ≤
            physicalClockEnergy (Equiv.refl (Fin 3)) β 0 s μ Y :=
  physicalClockGap_attained _ β 0 s 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ

theorem high_face_physical_clock_gap_attained (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β S 0,
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β S 0 μ X ∧
        ∀ Y ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β S 0,
          physicalClockEnergy (Equiv.refl (Fin 3)) β S 0 μ X ≤
            physicalClockEnergy (Equiv.refl (Fin 3)) β S 0 μ Y :=
  physicalClockGap_attained _ β S 0 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ

#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison_twenty
#print axioms Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison_twenty
#print axioms low_face_physical_gap_interval
#print axioms high_face_physical_gap_interval
#print axioms order102_physical_gap_interval
#print axioms order021_physical_gap_interval
#print axioms low_face_physical_clock_gap_attained
#print axioms high_face_physical_clock_gap_attained


/-! At beta zero this is only the spectral parameterization: nonzero
dimensionless spacings are not identified with a nonzero physical Hamiltonian. -/
end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap

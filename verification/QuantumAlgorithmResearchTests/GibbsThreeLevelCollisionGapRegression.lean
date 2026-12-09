import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-! Consumers keep the complete complex Rayleigh infima and actual physical gaps. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open MeasureTheory
namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionGapRegression
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open ThreeLevelPhysicalRayleighGap ThreeLevelCollisionRelabeling ThreeLevelCollisionGap
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem low_face_spectral_probability_gap (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison β s hs μ

theorem high_face_spectral_probability_gap (β S : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) S 0 ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) S 0 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) S 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison β S hS μ

theorem low_face_two_arbitrary_clocks (β s : ℝ) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s ν ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_pairwise_gap_comparison β s hs μ ν

theorem high_face_arbitrary_dirac_and_probability (β S t : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
      34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 (Measure.dirac t) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_pairwise_gap_comparison β S hS (Measure.dirac t) μ

theorem low_actual_physical_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β 0 s ≤ physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ ≤ 34 * physicalPlainGap (Equiv.refl (Fin 3)) β 0 s :=
  low_face_physical_gap_comparison β s hβ hs μ

theorem high_actual_physical_comparison (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β S 0 ≤ physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ ≤ 34 * physicalPlainGap (Equiv.refl (Fin 3)) β S 0 :=
  high_face_physical_gap_comparison β S hβ hS μ

theorem order102_actual_physical_comparison (β s : ℝ) (hβ : β ≠ 0) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ ≤ 34 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s :=
  order102_physical_gap_comparison β s hβ hs μ

theorem order021_actual_physical_comparison (β S : ℝ) (hβ : β ≠ 0) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ ≤ 34 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 :=
  order021_physical_gap_comparison β S hβ hS μ

theorem equal_energy_low_relabel_gap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (μ : Measure ℝ) :
    physicalClockGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ = physicalClockGap σ β 0 s μ :=
  physicalClockGap_lowSwap σ β s μ

theorem equal_energy_high_relabel_gap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (μ : Measure ℝ) :
    physicalClockGap (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ = physicalClockGap σ β S 0 μ :=
  physicalClockGap_highSwap σ β S μ

theorem scalar_endpoint_clock_independent (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β 0 0 μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ 0 0 := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.scalar_clock_gap_eq_plain σ β μ

theorem scalar_endpoint_positive (β : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 0 μ := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.scalar_clock_gap_positive β μ

theorem low_face_trace_and_relative_cap (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        min (34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 s) (16/15) :=
  low_face_clock_gap_bounds β s hs μ

theorem negative_beta_actual_high_face (S : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap (Equiv.refl (Fin 3)) (-2) S 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) (-2) S 0 ≤
        physicalClockGap (Equiv.refl (Fin 3)) (-2) S 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) (-2) S 0 μ ≤
        34 * physicalPlainGap (Equiv.refl (Fin 3)) (-2) S 0 :=
  high_face_physical_gap_comparison (-2) S (by norm_num) hS μ

theorem low_complete_physical_interval (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ physicalPlainGap (Equiv.refl (Fin 3)) β 0 x ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β 0 x ≤ physicalClockGap (Equiv.refl (Fin 3)) β 0 x μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β 0 x μ ≤
        min (20 * physicalPlainGap (Equiv.refl (Fin 3)) β 0 x) (16/15) :=
  low_face_physical_gap_interval β x hβ hx μ

theorem high_complete_physical_interval (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ physicalPlainGap (Equiv.refl (Fin 3)) β x 0 ∧
      physicalPlainGap (Equiv.refl (Fin 3)) β x 0 ≤ physicalClockGap (Equiv.refl (Fin 3)) β x 0 μ ∧
      physicalClockGap (Equiv.refl (Fin 3)) β x 0 μ ≤
        min (20 * physicalPlainGap (Equiv.refl (Fin 3)) β x 0) (16/15) :=
  high_face_physical_gap_interval β x hβ hx μ

theorem order102_complete_physical_interval (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 x ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 x ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 x μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 x μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 x) (16/15) :=
  order102_physical_gap_interval β x hβ hx μ

theorem order021_complete_physical_interval (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β x 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β x 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β x 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β x 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β x 0) (16/15) :=
  order021_physical_gap_interval β x hβ hx μ

theorem low_spectral_twenty (β x : ℝ) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 x ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 x ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 x μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 x μ ≤
        20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) 0 x :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_gap_comparison_twenty_all_beta β x hx μ

theorem low_two_clocks_twenty (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 x ν ≤
      20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 x μ :=
  (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.low_face_pairwise_gap_twenty β x hx μ ν) hβ

theorem low_finite_physical_minimum_attained (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β 0 x,
      physicalClockGap (Equiv.refl (Fin 3)) β 0 x μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β 0 x μ X ∧
        ∀ Y ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β 0 x,
          physicalClockEnergy (Equiv.refl (Fin 3)) β 0 x μ X ≤
            physicalClockEnergy (Equiv.refl (Fin 3)) β 0 x μ Y :=
  low_face_physical_clock_gap_attained β x hβ hx μ

theorem high_spectral_twenty (β x : ℝ) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) x 0 ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) x 0 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β x 0 μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β x 0 μ ≤
        20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap (Equiv.refl (Fin 3)) x 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_gap_comparison_twenty_all_beta β x hx μ

theorem high_two_clocks_twenty (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β x 0 ν ≤
      20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β x 0 μ :=
  (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.high_face_pairwise_gap_twenty β x hx μ ν) hβ

theorem high_finite_physical_minimum_attained (β x : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β x 0,
      physicalClockGap (Equiv.refl (Fin 3)) β x 0 μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β x 0 μ X ∧
        ∀ Y ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β x 0,
          physicalClockEnergy (Equiv.refl (Fin 3)) β x 0 μ X ≤
            physicalClockEnergy (Equiv.refl (Fin 3)) β x 0 μ Y :=
  high_face_physical_clock_gap_attained β x hβ hx μ

theorem explicit_floor_positive (x : ℝ) :
    0 < min (Real.exp (-x^2/4+x/2)) 1 / 60 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_pos x

theorem explicit_floor_plateau (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x = 1/60 := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_small_spacing x hx hx2

#print axioms low_complete_physical_interval
#print axioms high_complete_physical_interval
#print axioms order102_complete_physical_interval
#print axioms order021_complete_physical_interval
#print axioms low_finite_physical_minimum_attained
#print axioms high_finite_physical_minimum_attained

theorem zero_beta_spectral_gap_exact (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.spectral_clockGap_zero_beta σ S s μ

#print axioms zero_beta_spectral_gap_exact
#print axioms low_actual_physical_comparison
#print axioms high_actual_physical_comparison
#print axioms order102_actual_physical_comparison
#print axioms order021_actual_physical_comparison
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionGapRegression

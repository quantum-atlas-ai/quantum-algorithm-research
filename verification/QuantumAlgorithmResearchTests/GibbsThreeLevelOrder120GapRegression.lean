import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120Gap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelOrder120GapRegression
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open ThreeLevelPhysicalRayleighGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120 Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201
open ThreeLevelCollisionRelabeling ThreeLevelOrder120Gap

set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem low120_physical_interval (β s : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-s^2/4+s/2)) 1 / 60 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s) (16/15) :=
  low_face_physical_gap_interval β s hβ hx μ

theorem high120_physical_interval (β S : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-S^2/4+S/2)) 1 / 60 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0) (16/15) :=
  high_face_physical_gap_interval β S hβ hx μ

theorem low210_physical_interval (β s : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-s^2/4+s/2)) 1 / 60 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 β 0 s) (16/15) :=
  order210_low_physical_gap_interval β s hβ hx μ

theorem high102_physical_interval (β S : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    min (Real.exp (-S^2/4+S/2)) 1 / 60 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β S 0) (16/15) :=
  order102_high_physical_gap_interval β S hβ hx μ

theorem low_all_beta_spectral_comparison (β s : ℝ) (hx : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_gap_comparison β s hx μ

theorem low_all_probability_clock_pairs (β s : ℝ) (hx : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s ν ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_pairwise_gap_comparison β s hx μ ν

theorem low_finite_measure_minimum (β s : ℝ) (hx : 0 ≤ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s,
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_clock_gap_attained β s hx μ

theorem low_actual_physical_minimum (β s : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ X ≤ physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β 0 s μ Y :=
  low_face_physical_clock_gap_attained β s hβ hx μ

theorem high_all_beta_spectral_comparison (β S : ℝ) (hx : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_gap_comparison β S hx μ

theorem high_all_probability_clock_pairs (β S : ℝ) (hx : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 ν ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_pairwise_gap_comparison β S hx μ ν

theorem high_finite_measure_minimum (β S : ℝ) (hx : 0 ≤ S)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0,
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.high_face_clock_gap_attained β S hx μ

theorem high_actual_physical_minimum (β S : ℝ) (hβ : β ≠ 0) (hx : 0 ≤ S)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0,
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ = physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ∧
        ∀ Y ∈ physicalUnitInputs Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0,
          physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ X ≤ physicalClockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S 0 μ Y :=
  high_face_physical_clock_gap_attained β S hβ hx μ

theorem explicit_floor_strictly_positive (x : ℝ) :
    0 < min (Real.exp (-x^2/4+x/2)) 1 / 60 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_pos x

theorem finite_spacing_floor_plateau (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor x = 1/60 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor_small_spacing x hx hx2

theorem negative_beta_physical_model (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap.collisionGapFloor 1 ≤ physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (-1) 0 1 ∧
      physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (-1) 0 1 ≤ physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (-1) 0 1 μ ∧
      physicalClockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (-1) 0 1 μ ≤
        min (20 * physicalPlainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (-1) 0 1) (16/15) :=
  low_face_physical_gap_interval (-1) 1 (by norm_num) (by norm_num) μ

theorem zero_beta_spectral_model (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 1 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 1 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 0 1 μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 0 1 μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 1 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap.low_face_gap_comparison 0 1 (by norm_num) μ

#print axioms low120_physical_interval
#print axioms high120_physical_interval
#print axioms low210_physical_interval
#print axioms high102_physical_interval
#print axioms low_all_beta_spectral_comparison
#print axioms low_all_probability_clock_pairs
#print axioms low_finite_measure_minimum
#print axioms low_actual_physical_minimum
#print axioms high_all_beta_spectral_comparison
#print axioms high_all_probability_clock_pairs
#print axioms high_finite_measure_minimum
#print axioms high_actual_physical_minimum
#print axioms explicit_floor_strictly_positive
#print axioms finite_spacing_floor_plateau
#print axioms negative_beta_physical_model
#print axioms zero_beta_spectral_model

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelOrder120GapRegression

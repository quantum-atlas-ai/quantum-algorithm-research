import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelClockRayleighAttainment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace


/-! Independent consumers of full complex clock continuity and attained infima. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open ThreeLevelPhysicalRayleighGap ThreeLevelClockRayleighAttainment
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelClockRayleighAttainmentRegression
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem actual_time_flow_continuous_in_input (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (t : ℝ) :
    Continuous (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.timeConjugation σ E t) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.timeConjugation_input_continuous σ E t

theorem arbitrary_finite_clock_energy_continuous (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockEnergy_continuous σ β S s m B hcert μ

theorem arbitrary_finite_clock_minimum_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained σ β S s m B hcert μ

theorem beta_zero_spectral_clock_minimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s m B : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ 0 S s μ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained σ 0 S s m B hcert μ

theorem original_physical_clock_continuous (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (physicalClockEnergy σ β S s μ) :=
  physicalClockEnergy_continuous σ β S s m B hβ hcert μ

theorem original_physical_clock_minimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalClockGap σ β S s μ = physicalClockEnergy σ β S s μ X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalClockEnergy σ β S s μ X ≤ physicalClockEnergy σ β S s μ Y :=
  physicalClockGap_attained σ β S s m B hβ hcert μ

theorem low_collision_probability_minimizer (β s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs (Equiv.refl (Fin 3)) 0 s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β 0 s μ =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β 0 s μ X := by
  obtain ⟨X, hX, he, _⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained (Equiv.refl (Fin 3)) β 0 s 1 34
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ
  exact ⟨X, hX, he⟩

theorem high_collision_probability_minimizer (β S : ℝ) (hS : 0 ≤ S)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs (Equiv.refl (Fin 3)) S 0,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap (Equiv.refl (Fin 3)) β S 0 μ =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Equiv.refl (Fin 3)) β S 0 μ X := by
  obtain ⟨X, hX, he, _⟩ := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighAttainment.clockGap_attained (Equiv.refl (Fin 3)) β S 0 1 34
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ
  exact ⟨X, hX, he⟩

theorem low_collision_original_physical_minimizer (β s : ℝ) (hβ : β ≠ 0)
    (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β 0 s,
      physicalClockGap (Equiv.refl (Fin 3)) β 0 s μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β 0 s μ X := by
  obtain ⟨X, hX, he, _⟩ := physicalClockGap_attained (Equiv.refl (Fin 3)) β 0 s 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_scaledStackBounds s hs) μ
  exact ⟨X, hX, he⟩

theorem high_collision_original_physical_minimizer (β S : ℝ) (hβ : β ≠ 0)
    (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X ∈ physicalUnitInputs (Equiv.refl (Fin 3)) β S 0,
      physicalClockGap (Equiv.refl (Fin 3)) β S 0 μ =
        physicalClockEnergy (Equiv.refl (Fin 3)) β S 0 μ X := by
  obtain ⟨X, hX, he, _⟩ := physicalClockGap_attained (Equiv.refl (Fin 3)) β S 0 1 34 hβ
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_scaledStackBounds S hS) μ
  exact ⟨X, hX, he⟩

#print axioms actual_time_flow_continuous_in_input
#print axioms arbitrary_finite_clock_energy_continuous
#print axioms arbitrary_finite_clock_minimum_attained
#print axioms beta_zero_spectral_clock_minimum
#print axioms original_physical_clock_continuous
#print axioms original_physical_clock_minimum
#print axioms low_collision_probability_minimizer
#print axioms high_collision_probability_minimizer
#print axioms low_collision_original_physical_minimizer
#print axioms high_collision_original_physical_minimizer

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelClockRayleighAttainmentRegression

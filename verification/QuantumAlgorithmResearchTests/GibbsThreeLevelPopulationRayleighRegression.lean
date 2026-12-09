import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianClockRayleigh
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Independent consumers of the intrinsic population minimum and actual gap bridge. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationRayleighRegression
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem intrinsic_minimum_definition (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s =
      sInf (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s ''
        {X : Operator 4 | Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X = 1 ∧
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0}) := by
  have h : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs σ S s =
      {X : Operator 4 | Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X = 1 ∧
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0 ∧ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0} := by
    ext X
    simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs, Set.mem_ofPred_eq, and_assoc]
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum, h]

theorem complete_population_unit_domain (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs σ S s).Nonempty ∧ IsCompact (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs σ S s) :=
  ⟨Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs_nonempty σ S s, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs_isCompact σ S s⟩

theorem attained_population_minimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    ∃ X ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs σ S s,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X ∧
        ∀ Y ∈ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationUnitInputs σ S s,
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s Y :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum_attained σ S s

theorem strictly_positive_intrinsic_minimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum_pos σ S s

theorem exact_hilbert_schmidt_split (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationPart σ X) + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.hsSquare_population_fast σ X

theorem exact_invariant_mass_split (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.populationPart σ X) + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.invariantMass_population_fast σ S s X

theorem full_complex_mass_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4)
    (hX : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    min (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s) 1 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.invariantMass_lower σ S s X hX

theorem population_mass_rayleigh_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) (X : Operator 4)
    (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0)
    (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies S s)) X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum_mul_hsSquare_le σ S s X hf ho

theorem actual_plain_gap_floor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s B : ℝ)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B) :
    min (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s) 1 / 12 ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.plainGap_lower σ S s B hcert

theorem population_clock_is_plain (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4)
    (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S s μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.clockEnergy_eq_plain_of_fastPart_zero σ β S s μ X hf

theorem beta_zero_population_clock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : Operator 4)
    (hf : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ 0 S s μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.clockEnergy_eq_plain_of_fastPart_zero σ 0 S s μ X hf

theorem actual_population_clock_trial (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ)
    (hpop : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (5/3 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ (5/3 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.populationMinimum σ S s :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.clockGap_le_populationMinimum σ β S s hpop μ

theorem actual_conditional_factor_twenty (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s B : ℝ) (hβ : β ≠ 0)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s 1 B)
    (hpop : ∀ X : Operator 4, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart σ X = 0 →
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy σ S s X ≤ (5/3 : ℝ) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass σ S s X)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s ≤ Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ∧
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ ≤ 20 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  (fun (_hβ : β ≠ 0) =>
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPopulationRayleigh.clockGap_comparison_twenty σ β S s B hcert hpop μ) hβ

#print axioms intrinsic_minimum_definition
#print axioms complete_population_unit_domain
#print axioms attained_population_minimum
#print axioms strictly_positive_intrinsic_minimum
#print axioms exact_hilbert_schmidt_split
#print axioms exact_invariant_mass_split
#print axioms full_complex_mass_floor
#print axioms population_mass_rayleigh_floor
#print axioms actual_plain_gap_floor
#print axioms population_clock_is_plain
#print axioms beta_zero_population_clock
#print axioms actual_population_clock_trial
#print axioms actual_conditional_factor_twenty

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelPopulationRayleighRegression

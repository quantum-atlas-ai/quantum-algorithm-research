import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalRayleighGap
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-! Independent consumers of the original normalized physical Rayleigh infima. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelPhysicalBridge
open ThreeLevelPhysicalRayleighGap
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelPhysicalRayleighGapRegression
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem actual_gibbs_unit_sphere (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    {X : Operator 4 | Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.hsSquare X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs
        (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β)) X = 0} =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.unitInputs σ S s :=
  physicalUnitInputs_eq σ β S s hβ

theorem original_plain_rayleigh_infimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    sInf ((fun X : Operator 4 =>
      physicalDllPlainEnergy (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X) ''
          physicalUnitInputs σ β S s) = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.plainGap σ S s :=
  physicalPlainGap_eq σ β S s hβ

theorem original_time_rayleigh_infimum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) :
    sInf ((fun X : Operator 4 =>
      ∫ t : ℝ, physicalDllTimePlainEnergy
        (spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s))
        (spectralHamiltonian_isHermitian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s)) β (-t)
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) ''
          physicalUnitInputs σ β S s) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockRayleighGap.clockGap σ β S s μ :=
  physicalClockGap_eq σ β S s hβ μ

theorem actual_plain_minimum_attained (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    ∃ X ∈ physicalUnitInputs σ β S s,
      physicalPlainGap σ β S s = physicalPlainEnergy σ β S s X ∧
        ∀ Y ∈ physicalUnitInputs σ β S s,
          physicalPlainEnergy σ β S s X ≤ physicalPlainEnergy σ β S s Y :=
  physicalPlainGap_attained σ β S s hβ

theorem conditional_physical_gap_interval (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < physicalPlainGap σ β S s ∧
      physicalPlainGap σ β S s ≤ physicalClockGap σ β S s μ ∧
      physicalClockGap σ β S s μ ≤ (B/m) * physicalPlainGap σ β S s :=
  physicalGap_comparison σ β S s m B hβ hm hB hcert μ

theorem two_probability_clocks (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s m B : ℝ)
    (hβ : β ≠ 0) (hm : 0 < m) (hB : 0 ≤ B)
    (hcert : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.ScaledStackBounds σ S s m B)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    physicalClockGap σ β S s ν ≤ (B/m) * physicalClockGap σ β S s μ :=
  physicalClockGap_pairwise_comparison σ β S s m B hβ hm hB hcert μ ν

theorem physical_trial_upper_bound (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    physicalClockGap σ β S s μ ≤ (16/15 : ℝ) :=
  physicalClockGap_le_sixteen_fifteenths σ β S s hβ μ

theorem physical_plain_trial_bound (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalPlainGap σ β S s ≤ (16/15 : ℝ) :=
  physicalPlainGap_le_sixteen_fifteenths σ β S s hβ

theorem physical_zero_clock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s : ℝ) (hβ : β ≠ 0) :
    physicalClockGap σ β S s (Measure.dirac 0) = physicalPlainGap σ β S s :=
  physicalClockGap_dirac_zero σ β S s hβ

theorem equal_hamiltonian_unit_sphere (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t)) :
    physicalUnitInputs σ β S s = physicalUnitInputs τ β T t :=
  physicalUnitInputs_eq_of_spectralHamiltonian_eq σ τ β S s T t hH

theorem equal_hamiltonian_plain_gaps (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t)) :
    physicalPlainGap σ β S s = physicalPlainGap τ β T t :=
  physicalPlainGap_eq_of_spectralHamiltonian_eq σ τ β S s T t hH

theorem equal_hamiltonian_clock_gaps (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S s T t : ℝ)
    (hH : spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S s) =
      spectralHamiltonian τ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β T t))
    (μ : Measure ℝ) :
    physicalClockGap σ β S s μ = physicalClockGap τ β T t μ :=
  physicalClockGap_eq_of_spectralHamiltonian_eq σ τ β S s T t hH μ

#print axioms actual_gibbs_unit_sphere
#print axioms original_plain_rayleigh_infimum
#print axioms original_time_rayleigh_infimum
#print axioms actual_plain_minimum_attained
#print axioms conditional_physical_gap_interval
#print axioms two_probability_clocks
#print axioms physical_trial_upper_bound
#print axioms physical_plain_trial_bound
#print axioms physical_zero_clock
#print axioms equal_hamiltonian_unit_sphere
#print axioms equal_hamiltonian_plain_gaps
#print axioms equal_hamiltonian_clock_gaps

end
end QuantumAlgorithmResearchTests.GibbsThreeLevelPhysicalRayleighGapRegression

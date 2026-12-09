import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-! Independent actual-Hamiltonian and normalized-source consumers for tied labels. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelPhysicalBridge ThreeLevelCollisionRelabeling
open Matrix MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionRelabelingRegression
set_option autoImplicit false
set_option warningAsError true

theorem low_order_labels : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 0, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 1, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 2) = (1,0,2) := by decide

theorem high_order_labels : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 0, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 1, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 2) = (0,2,1) := by decide

theorem any_energy_preserving_permutation (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (hE : ∀ i, E (τ i) = E i) :
    spectralHamiltonian (τ.trans σ) E = spectralHamiltonian σ E :=
  spectralHamiltonian_relabel σ τ E hE

theorem low_hamiltonian_all_real_parameters (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) :=
  spectralHamiltonian_lowSwap σ β s

theorem high_hamiltonian_all_real_parameters (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) :
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) :=
  spectralHamiltonian_highSwap σ β S

theorem beta_zero_hamiltonian_identities (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (S s : ℝ) :
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies 0 0 s) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies 0 0 s) ∧
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies 0 S 0) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies 0 S 0) :=
  ⟨spectralHamiltonian_lowSwap σ 0 s, spectralHamiltonian_highSwap σ 0 S⟩

theorem original_source_energy_low (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s t : ℝ) (X : Operator 4) :
    physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
    physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X :=
  physicalTimeEnergy_lowSwap σ β s t X

theorem original_source_energy_high (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S t : ℝ) (X : Operator 4) :
    physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
    physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X :=
  physicalTimeEnergy_highSwap σ β S t X

theorem arbitrary_measure_low_clock_identity (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β 0 s μ X :=
  clockEnergy_lowSwap σ β s hβ μ X

theorem arbitrary_measure_high_clock_identity (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S 0 μ X :=
  clockEnergy_highSwap σ β S hβ μ X

theorem order102_original_physical_comparison (β s : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
      34 * (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) :=
  order102_physicalTimeAverage_comparison β s hβ hgap μ ν X

theorem order021_original_physical_comparison (β S : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂ν) ≤
      34 * (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) :=
  order021_physicalTimeAverage_comparison β S hβ hgap μ ν X

theorem order102_spectral_clock_comparison (β s : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ X :=
  order102_clockEnergy_comparison β s hβ hgap μ ν X

theorem order021_spectral_clock_comparison (β S : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ X :=
  order021_clockEnergy_comparison β S hβ hgap μ ν X

#print axioms low_order_labels
#print axioms high_order_labels
#print axioms any_energy_preserving_permutation
#print axioms low_hamiltonian_all_real_parameters
#print axioms high_hamiltonian_all_real_parameters
#print axioms beta_zero_hamiltonian_identities
#print axioms original_source_energy_low
#print axioms original_source_energy_high
#print axioms arbitrary_measure_low_clock_identity
#print axioms arbitrary_measure_high_clock_identity
#print axioms order102_original_physical_comparison
#print axioms order021_original_physical_comparison
#print axioms order102_spectral_clock_comparison
#print axioms order021_spectral_clock_comparison

end QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionRelabelingRegression

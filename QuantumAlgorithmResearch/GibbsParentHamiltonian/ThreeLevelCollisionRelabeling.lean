import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelHighCollisionFace
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations


/-!
# Physical collision forms under relabeling of coincident levels

Exchanging equal-energy projectors leaves the actual Hamiltonian and original
normalized source-time energy unchanged. The two completed order012 face
comparisons therefore also cover order102 on S=0 and order021 on s=0.
No equality of scaled-coordinate masses or raw coordinate certificates is
asserted: the transport is directly through the actual physical Hamiltonian.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling
open ThreeLevelInvariant ThreeLevelPhysicalBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section

/-- Any permutation preserving the assigned energy vector is only a relabeling
of the same actual Hermitian operator. -/
theorem spectralHamiltonian_relabel (σ τ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (hE : ∀ i, E (τ i) = E i) :
    spectralHamiltonian (τ.trans σ) E = spectralHamiltonian σ E := by
  unfold spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors
  simpa only [Equiv.trans_apply, hE] using
    (Equiv.sum_comp τ (fun i : Fin 3 =>
      (E i : ℂ) • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors (σ i)))

theorem spectralHamiltonian_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) :
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) := by
  apply spectralHamiltonian_relabel
  intro i
  fin_cases i <;> simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies, Equiv.swap_apply_def]

theorem spectralHamiltonian_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) :
    spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) =
      spectralHamiltonian σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) := by
  apply spectralHamiltonian_relabel
  intro i
  fin_cases i <;> simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.lowEnergies, Equiv.swap_apply_def]

theorem physicalTimeEnergy_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s t : ℝ) (X : Operator 4) :
    physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
    physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X := by
  simp only [spectralHamiltonian_lowSwap]

theorem physicalTimeAverage_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ)
    (μ : Measure ℝ) (X : Operator 4) :
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) =
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simp_rw [physicalTimeEnergy_lowSwap]

theorem clockEnergy_lowSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β s : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β 0 s μ X := by
  rw [clockEnergy_eq_physicalTimeAverage (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.lowSwap σ) β 0 s hβ,
    clockEnergy_eq_physicalTimeAverage σ β 0 s hβ]
  exact physicalTimeAverage_lowSwap σ β s μ X

theorem physicalTimeEnergy_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S t : ℝ) (X : Operator 4) :
    physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
    physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X := by
  simp only [spectralHamiltonian_highSwap]

theorem physicalTimeAverage_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ)
    (μ : Measure ℝ) (X : Operator 4) :
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) =
    (∫ t : ℝ, physicalDllTimePlainEnergy
      (spectralHamiltonian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      (spectralHamiltonian_isHermitian (σ) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0))
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simp_rw [physicalTimeEnergy_highSwap]

theorem clockEnergy_highSwap (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (β S : ℝ) (hβ : β ≠ 0)
    (μ : Measure ℝ) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 μ X = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy σ β S 0 μ X := by
  rw [clockEnergy_eq_physicalTimeAverage (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.highSwap σ) β S 0 hβ,
    clockEnergy_eq_physicalTimeAverage σ β S 0 hβ]
  exact physicalTimeAverage_highSwap σ β S μ X

/-- Unconditional comparison for the original normalized physical sources
after exchanging the two coincident energy labels. -/
theorem order102_physicalTimeAverage_comparison (β s : ℝ)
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
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102]
  rw [physicalTimeAverage_lowSwap, physicalTimeAverage_lowSwap]
  exact ThreeLevelCollisionFace.collision_physicalTimeAverage_comparison β s hβ hgap μ ν X

theorem order102_clockEnergy_comparison (β s : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ s)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 β 0 s μ X := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102]
  rw [clockEnergy_lowSwap _ β s hβ, clockEnergy_lowSwap _ β s hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionFace.collision_clockEnergy_comparison β s hgap μ ν X

/-- Unconditional comparison for the original normalized physical sources
after exchanging the two coincident energy labels. -/
theorem order021_physicalTimeAverage_comparison (β S : ℝ)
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
      β (-t) (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X ∂μ) := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021]
  rw [physicalTimeAverage_highSwap, physicalTimeAverage_highSwap]
  exact ThreeLevelHighCollisionFace.collision_physicalTimeAverage_comparison β S hβ hgap μ ν X

theorem order021_clockEnergy_comparison (β S : ℝ)
    (hβ : β ≠ 0) (hgap : 0 ≤ S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 ν X ≤ 34 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.clockEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 β S 0 μ X := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021]
  rw [clockEnergy_highSwap _ β S hβ, clockEnergy_highSwap _ β S hβ]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelHighCollisionFace.collision_clockEnergy_comparison β S hgap μ ν X

#print axioms spectralHamiltonian_relabel
#print axioms spectralHamiltonian_lowSwap
#print axioms spectralHamiltonian_highSwap
#print axioms physicalTimeEnergy_lowSwap
#print axioms physicalTimeEnergy_highSwap
#print axioms clockEnergy_lowSwap
#print axioms clockEnergy_highSwap
#print axioms order102_physicalTimeAverage_comparison
#print axioms order021_physicalTimeAverage_comparison
#print axioms order102_clockEnergy_comparison
#print axioms order021_clockEnergy_comparison

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling

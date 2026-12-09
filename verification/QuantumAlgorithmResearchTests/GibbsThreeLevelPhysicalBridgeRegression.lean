import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual


/-! Strict external consumers of the actual Gaussian and real-time bridge,
including zero temperature parameter, repeated energies, and the original cell. -/

open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelPhysicalBridge

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

theorem arbitrary_complex_source (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (A : Operator 4) :
    physicalFilteredProposal (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β A =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => β * E i)) A :=
  physicalFilteredProposal_eq_spectralFilter σ E β A

theorem zero_parameter_keeps_all_six_sources
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (k : Fin 6) :
    physicalFilteredProposal (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) 0 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k := by
  rw [physicalFilteredProposal_eq_spectralFilter]
  have hw : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => (0 : ℝ) * E i) = (fun _ _ => 1) := by
    ext i j
    simp only [zero_mul, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights, sub_self, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianAmplitude_zero]
  rw [hw, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter_one]

theorem scalar_hamiltonian_keeps_arbitrary_source
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c β : ℝ) (A : Operator 4) :
    physicalFilteredProposal (spectralHamiltonian σ (fun _ => c))
      (spectralHamiltonian_isHermitian σ (fun _ => c)) β A = A := by
  rw [physicalFilteredProposal_eq_spectralFilter]
  have hw : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun _ : Fin 3 => β * c) = (fun _ _ => 1) := by
    ext i j
    simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights, sub_self, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianAmplitude_zero]
  rw [hw, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter_one]

theorem lower_energy_collision (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * (![0, 0, s] : Fin 3 → ℝ) i) k =
      physicalFilteredProposal (spectralHamiltonian σ ![0, 0, s])
        (spectralHamiltonian_isHermitian σ ![0, 0, s]) β
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) :=
  gaussianSource_eq_physicalFilteredProposal σ ![0, 0, s] β k

theorem upper_energy_collision (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * (![0, s, s] : Fin 3 → ℝ) i) k =
      physicalFilteredProposal (spectralHamiltonian σ ![0, s, s])
        (spectralHamiltonian_isHermitian σ ![0, s, s]) β
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) :=
  gaussianSource_eq_physicalFilteredProposal σ ![0, s, s] β k

theorem original_hamiltonian (s x c : ℝ) :
    spectralHamiltonian (Equiv.refl (Fin 3))
      (fun i => s + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.energies x c i) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.cellHamiltonian s x c := by
  simp only [spectralHamiltonian, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors,
    Equiv.refl_apply, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.cellHamiltonian, Complex.ofReal_add]

theorem original_gaussian_source (x c : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.gaussianSource x c k =
      physicalFilteredProposal
        (spectralHamiltonian (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.energies x c))
        (spectralHamiltonian_isHermitian (Equiv.refl (Fin 3))
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.energies x c)) 1 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) := by
  rw [← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource_original_family]
  simpa only [one_mul] using gaussianSource_eq_physicalFilteredProposal
    (Equiv.refl (Fin 3)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.energies x c) 1 k

theorem original_real_time_integral (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * E i) k =
      ∫ t, physicalRealTimeEvolution (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) t (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
        ∂dllProposalMeasure β :=
  gaussianSource_eq_gaussianIntegral σ E β k

theorem actual_time_conjugation (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (t : ℝ) (A : Operator 4) :
    physicalRealTimeEvolution (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) t A =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (E i) t) * A *
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (E i) t))ᴴ :=
  physicalRealTimeEvolution_eq_populationConjugation σ E t A

theorem scalar_time_orbit (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (c t : ℝ) (A : Operator 4) :
    physicalRealTimeEvolution (spectralHamiltonian σ (fun _ => c))
      (spectralHamiltonian_isHermitian σ (fun _ => c)) t A = A := by
  rw [physicalRealTimeEvolution_eq_spectralFilter]
  have hw : (fun i j : Fin 3 => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (c - c) t) = (fun _ _ => 1) := by
    funext i j
    simp [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
  rw [hw, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter_one]

#print axioms arbitrary_complex_source
#print axioms zero_parameter_keeps_all_six_sources
#print axioms scalar_hamiltonian_keeps_arbitrary_source
#print axioms lower_energy_collision
#print axioms upper_energy_collision
#print axioms original_hamiltonian
#print axioms original_gaussian_source
#print axioms original_real_time_integral
#print axioms actual_time_conjugation
#print axioms scalar_time_orbit

end

end QuantumAlgorithmResearchTests.GibbsThreeLevelPhysicalBridge

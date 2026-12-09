import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-! External consumers that use the original normalized Gibbs object and the
original parent factor, including both kinds of repeated energy. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelThermalBridge

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

theorem arbitrary_source_parent_factor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (A X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β)
      (physicalFilteredProposal (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β A) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (β * E i))
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => β * E i)) A X :=
  parentFactor_eq_thermalGradient σ E β A X

theorem actual_six_source_factor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) (X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β)
      (physicalFilteredProposal (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * E i) k X :=
  (actualGradient_eq_parentFactor σ E β k X).symm

theorem zero_parameter_commutator (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (k : Fin 6) (X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) 0)
      (physicalFilteredProposal (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) 0 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k := by
  rw [← actualGradient_eq_parentFactor]
  simp only [zero_mul]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_zero_energies σ k X

theorem lower_collision_parent_factor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s β : ℝ)
    (k : Fin 6) (X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ ![0, 0, s])
      (spectralHamiltonian_isHermitian σ ![0, 0, s]) β)
      (physicalFilteredProposal (spectralHamiltonian σ ![0, 0, s])
        (spectralHamiltonian_isHermitian σ ![0, 0, s]) β
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * (![0, 0, s] : Fin 3 → ℝ) i) k X :=
  actual_six_source_factor σ ![0, 0, s] β k X

theorem upper_collision_parent_factor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s β : ℝ)
    (k : Fin 6) (X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ ![0, s, s])
      (spectralHamiltonian_isHermitian σ ![0, s, s]) β)
      (physicalFilteredProposal (spectralHamiltonian σ ![0, s, s])
        (spectralHamiltonian_isHermitian σ ![0, s, s]) β
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * (![0, s, s] : Fin 3 → ℝ) i) k X :=
  actual_six_source_factor σ ![0, s, s] β k X

theorem true_normalized_gibbs_root (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    CFC.sqrt (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β) =
      (((quarterPartition σ E β)⁻¹ : ℂ) ^ 2) •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (fun i => β * E i) :=
  sqrt_hermGibbs_eq_gibbsRoot σ E β

theorem actual_gibbs_root_is_killed (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) :
    parentFactor (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β)
      (physicalFilteredProposal (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k))
      (CFC.sqrt (hermGibbs (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β)) = 0 := by
  rw [sqrt_hermGibbs_eq_gibbsRoot, map_smul,
    ← actualGradient_eq_parentFactor, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_gibbs, smul_zero]

theorem full_functional_calculus_at_collisions (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (s : ℝ) (f : ℝ → ℂ) :
    hermFunctionalCalculus (spectralHamiltonian σ ![0, s, s])
      (spectralHamiltonian_isHermitian σ ![0, s, s]) f =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => f ((![0, s, s] : Fin 3 → ℝ) i)) :=
  functionalCalculus_eq_population σ ![0, s, s] f

theorem nonzero_gibbs_line_scale (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    (((quarterPartition σ E β)⁻¹ : ℂ) ^ 2) ≠ 0 :=
  quarterPartition_inv_sq_ne_zero σ E β

theorem zero_parameter_physical_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (X : Operator 4) :
    physicalDllPlainEnergy (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) 0
      (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
      (1 / 12 : ℝ) * ∑ k : Fin 6,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * X - X * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)).re := by
  rw [physicalDllPlainEnergy_eq_actualGradient_mass]
  simp only [zero_mul, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient_zero_energies]

#print axioms arbitrary_source_parent_factor
#print axioms actual_six_source_factor
#print axioms zero_parameter_commutator
#print axioms lower_collision_parent_factor
#print axioms upper_collision_parent_factor
#print axioms true_normalized_gibbs_root
#print axioms actual_gibbs_root_is_killed
#print axioms full_functional_calculus_at_collisions
#print axioms nonzero_gibbs_line_scale
#print axioms zero_parameter_physical_mass

end

end QuantumAlgorithmResearchTests.GibbsThreeLevelThermalBridge

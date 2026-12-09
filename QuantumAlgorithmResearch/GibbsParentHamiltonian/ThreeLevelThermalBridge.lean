import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteCellWordRecovery
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


/-!
# Actual Gibbs thermal factors on the three-level spectral flags

The spectral population fourth root is identified with the fourth root of the
original normalized Gibbs matrix, up to its positive scalar partition factor.
That scalar cancels inside each actual parent factor.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge

open ThreeLevelPhysicalBridge

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

/-- Functional calculus acts by the stated eigenvalue on an entire eigenspace,
without choosing a basis inside that eigenspace. -/
theorem functionalCalculus_mul_eigenmatrix
    {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (P : Operator D) (e : ℝ) (he : H * P = (e : ℂ) • P) (f : ℝ → ℂ) :
    hermFunctionalCalculus H hH f * P = f e • P := by
  apply hermEnergyCoordinates_injective H hH
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_hermFunctionalCalculus,
    hermEnergyCoordinates_smul]
  have hec := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH) he
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_hamiltonian,
    hermEnergyCoordinates_smul] at hec
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hz : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH P i j = 0
  · simp only [hz, mul_zero]
  · have heij := congrArg (fun M : Operator D => M i j) hec
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at heij
    have hev : hH.eigenvalues i = e := by
      exact_mod_cast mul_right_cancel₀ hz heij
    rw [hev]

/-- All finite scalar functions of the same physical Hamiltonian are population
matrices, including at collisions. -/
theorem functionalCalculus_eq_population (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (f : ℝ → ℂ) :
    hermFunctionalCalculus (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) f =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => f (E i)) := by
  calc
    _ = hermFunctionalCalculus (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) f * (∑ i, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i) := by
      rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors_sum, Matrix.mul_one]
    _ = ∑ i, hermFunctionalCalculus (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) f * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ i := by
      rw [Matrix.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact functionalCalculus_mul_eigenmatrix _ _ _ (E i)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_mul_projector σ (fun j => (E j : ℂ)) i) f

theorem matrixExponential_eq_population (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (z : ℂ) :
    NormedSpace.exp (z • spectralHamiltonian σ E) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Complex.exp (z * (E i : ℂ))) := by
  rw [← hermFunctionalCalculus_complex_exp (spectralHamiltonian σ E)
    (spectralHamiltonian_isHermitian σ E), functionalCalculus_eq_population]

theorem real_matrixExponential_eq_population (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • spectralHamiltonian σ E) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp (s * E i)) := by
  rw [← hermFunctionalCalculus_real_exp (spectralHamiltonian σ E)
    (spectralHamiltonian_isHermitian σ E), functionalCalculus_eq_population]
  rfl

/-- The actual partition factor is strictly positive for every real inverse
temperature and every finite real energy list. -/
def quarterPartition (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition (spectralHamiltonian_isHermitian σ E).eigenvalues β))

theorem quarterPartition_pos (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    0 < quarterPartition σ E β :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsPartition_pos _ _))

theorem fourthRoot_hermGibbs_eq_population (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) :
    fourthRoot (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β) =
      ((quarterPartition σ E β)⁻¹ : ℂ) •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (β * E i)) := by
  rw [finiteCell_quarterRoot_factorization, real_matrixExponential_eq_population]
  change ((quarterPartition σ E β)⁻¹ : ℂ) •
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp ((-β / 4) * E i)) = _
  congr 2
  funext i
  unfold Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude
  congr 1
  ring

theorem population_inv_eq (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (d : Fin 3 → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ d)⁻¹ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (d i)⁻¹) :=
  Matrix.inv_eq_left_inv (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_inverse_left σ d hd)

/-- The true normalized Gibbs square root spans exactly the previously used
population Gibbs line, with a nonzero scalar partition factor. -/
theorem sqrt_hermGibbs_eq_gibbsRoot (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    CFC.sqrt (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β) =
      (((quarterPartition σ E β)⁻¹ : ℂ) ^ 2) •
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gibbsRoot σ (fun i => β * E i) := by
  rw [← fourthRoot_mul_self, fourthRoot_hermGibbs_eq_population]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_square, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarter_square_population]
  simp only [pow_two]

theorem quarterPartition_inv_sq_ne_zero (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    (((quarterPartition σ E β)⁻¹ : ℂ) ^ 2) ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast inv_ne_zero (ne_of_gt (quarterPartition_pos σ E β))

/-- Both sharp and flat factors use the actual normalized Gibbs matrix; the
scalar partition factor cancels before the comparison is made. -/
theorem parentFactor_eq_thermalGradient (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (A X : Operator 4) :
    parentFactor (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β)
      (physicalFilteredProposal (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β A) X =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (β * E i))
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => β * E i)) A X := by
  let c : ℂ := ((quarterPartition σ E β)⁻¹ : ℂ)
  let d : Fin 3 → ℂ := fun i => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude (β * E i)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast inv_ne_zero (ne_of_gt (quarterPartition_pos σ E β))
  have hd : ∀ i, c * d i ≠ 0 := by
    intro i
    exact mul_ne_zero hc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.quarterAmplitude_ne_zero _)
  have hr : fourthRoot (hermGibbs (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => c * d i) := by
    rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_smul]
    exact fourthRoot_hermGibbs_eq_population σ E β
  rw [parentFactor_apply]
  unfold sharp flat
  rw [hr, population_inv_eq σ _ hd, physicalFilteredProposal_eq_spectralFilter]
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient σ (fun i => c * d i)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => β * E i)) A X = _
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient_quarter_scale σ d _ A X c hc

/-- Exact equality of every actual source factor on the full complex operator
space, for all six original physical Pauli sources. -/
theorem actualGradient_eq_parentFactor (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) (X : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * E i) k X =
      parentFactor (hermGibbs (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β)
        (physicalFilteredProposal (spectralHamiltonian σ E)
          (spectralHamiltonian_isHermitian σ E) β (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X :=
  (parentFactor_eq_thermalGradient σ E β (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X).symm

/-- The canonical physical DLL source is exactly its original half-mass sum
of filtered parent-factor squares. -/
theorem physicalDllPlainEnergy_eq_factorSum {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllPlainEnergy H hH β A X =
      ((1 / 2 : ℂ) * ∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)
        (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β (A p)) X)).re := by
  unfold physicalDllPlainEnergy
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered]
  rfl

/-- The original normalization of all six physical Pauli sources and the DLL
half-mass give exactly the one-twelfth full-space energy used in the certificate. -/
theorem physicalDllPlainEnergy_eq_actualGradient_mass (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (X : Operator 4) :
    physicalDllPlainEnergy (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β
      (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X =
      (1 / 12 : ℝ) * ∑ k : Fin 6,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * E i) k X)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient σ (fun i => β * E i) k X)).re := by
  rw [physicalDllPlainEnergy_eq_factorSum]
  have hfactor (k : Fin 6) :
      parentFactor (hermGibbs (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) β)
        (physicalFilteredProposal (spectralHamiltonian σ E)
          (spectralHamiltonian_isHermitian σ E) β
          (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) X =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (fun i => β * E i) k X :=
    parentFactor_eq_thermalGradient σ E β _ X
  simp_rw [hfactor]
  change ((1 / 2 : ℂ) * ∑ k : Fin 6,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.hsPair (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (fun i => β * E i) k X)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalizedActualGradient σ (fun i => β * E i) k X)).re = _
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.normalized_parent_mass]
  norm_num [Complex.mul_re, Complex.re_sum, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.hsPair, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

#print axioms functionalCalculus_mul_eigenmatrix
#print axioms functionalCalculus_eq_population
#print axioms matrixExponential_eq_population
#print axioms real_matrixExponential_eq_population
#print axioms quarterPartition_pos
#print axioms fourthRoot_hermGibbs_eq_population
#print axioms population_inv_eq
#print axioms sqrt_hermGibbs_eq_gibbsRoot
#print axioms quarterPartition_inv_sq_ne_zero
#print axioms parentFactor_eq_thermalGradient
#print axioms actualGradient_eq_parentFactor
#print axioms physicalDllPlainEnergy_eq_factorSum
#print axioms physicalDllPlainEnergy_eq_actualGradient_mass

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelThermalBridge

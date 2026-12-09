import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralMultiplier
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual


/-!
# The physical Gaussian proposal for the three-level spectral flags

The finite Gaussian block model is identified with the original physical
proposal and its real Gaussian matrix-exponential integral. The same block
decomposition identifies the actual real-time orbit. All three spectral labels
may coincide; no choice of eigenvectors, gap hypothesis, or positive spacing
is required.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge


set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

/-- The actual Hermitian Hamiltonian with the prescribed physical spectral flags. -/
def spectralHamiltonian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) : Operator 4 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (E i : ℂ))

theorem spectralHamiltonian_isHermitian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    (spectralHamiltonian σ E).IsHermitian := by
  change (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (E i : ℂ)))ᴴ = _
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_adjoint]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rfl

/-- A full physical spectral block, with its original complex matrix entries. -/
def spectralBlock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A : Operator 4) (ij : Fin 3 × Fin 3) :
    Operator 4 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.1 * A * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.2

theorem spectralBlock_sum (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (A : Operator 4) :
    (∑ ij : Fin 3 × Fin 3, spectralBlock σ A ij) = A := by
  simpa only [Fintype.sum_prod_type, spectralBlock, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter, one_smul]
    using Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter_one σ A

theorem hamiltonian_mul_spectralBlock (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (A : Operator 4) (ij : Fin 3 × Fin 3) :
    spectralHamiltonian σ E * spectralBlock σ A ij =
      (E ij.1 : ℂ) • spectralBlock σ A ij := by
  calc
    _ = (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (E i : ℂ)) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.1) *
        A * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.2 := by
      simp only [spectralHamiltonian, spectralBlock, Matrix.mul_assoc]
    _ = _ := by
      rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_mul_projector]
      simp only [Matrix.smul_mul, spectralBlock]

theorem spectralBlock_mul_hamiltonian (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (A : Operator 4) (ij : Fin 3 × Fin 3) :
    spectralBlock σ A ij * spectralHamiltonian σ E =
      (E ij.2 : ℂ) • spectralBlock σ A ij := by
  calc
    _ = (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.1 * A) *
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors σ ij.2 * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => (E i : ℂ))) := by
      simp only [spectralHamiltonian, spectralBlock, Matrix.mul_assoc]
    _ = _ := by
      rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.projector_mul_population]
      simp only [Matrix.mul_smul, spectralBlock]

theorem spectralBlock_bohr (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (A : Operator 4) (ij : Fin 3 × Fin 3) :
    spectralHamiltonian σ E * spectralBlock σ A ij -
        spectralBlock σ A ij * spectralHamiltonian σ E =
      ((E ij.1 - E ij.2 : ℝ) : ℂ) • spectralBlock σ A ij := by
  rw [hamiltonian_mul_spectralBlock, spectralBlock_mul_hamiltonian,
    Complex.ofReal_sub, sub_smul]

/-- Arbitrary scalar functions of the true commutator frequencies act blockwise,
including repeated and zero frequencies. -/
theorem physicalBohrSum_eq_spectralFilter (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (A : Operator 4) (f : ℝ → ℂ) :
    (∑ a : Fin 4 × Fin 4,
      f (hermPhysicalBohrFrequencies (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) a) •
      hermPhysicalBohrFamily (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) A a) =
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (fun i j => f (E i - E j)) A := by
  have h := physicalBohrSum_eq_eigenDecomposition
    (spectralHamiltonian σ E) (spectralHamiltonian_isHermitian σ E)
    A (spectralBlock σ A) (fun ij => E ij.1 - E ij.2)
    (spectralBlock_sum σ A) (spectralBlock_bohr σ E A) f
  simpa only [Fintype.sum_prod_type, spectralBlock, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter] using h

theorem physicalFilteredProposal_eq_spectralFilter (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (A : Operator 4) :
    physicalFilteredProposal (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β A =
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights (fun i => β * E i)) A := by
  change (∑ a : Fin 4 × Fin 4,
    (dllGaussianFilter β (hermPhysicalBohrFrequencies (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) a) : ℂ) •
    hermPhysicalBohrFamily (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) A a) = _
  rw [physicalBohrSum_eq_spectralFilter σ E A (fun ν => (dllGaussianFilter β ν : ℂ))]
  congr 1
  funext i j
  unfold dllGaussianFilter Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianWeights Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianAmplitude Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.cexp
  congr 2
  ring

/-- All six literal local Pauli sources agree with the actual physical proposal. -/
theorem gaussianSource_eq_physicalFilteredProposal (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (E : Fin 3 → ℝ) (β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * E i) k =
    physicalFilteredProposal (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) β (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) := by
  exact (physicalFilteredProposal_eq_spectralFilter σ E β _).symm

/-- The finite spectral formula is the original real-time Gaussian integral. -/
theorem gaussianSource_eq_gaussianIntegral (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * E i) k =
      ∫ t, physicalRealTimeEvolution (spectralHamiltonian σ E)
        (spectralHamiltonian_isHermitian σ E) t (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)
        ∂dllProposalMeasure β := by
  rw [gaussianSource_eq_physicalFilteredProposal,
    physicalFilteredProposal_eq_gaussianIntegral]

/-- The integrand uses the original power-series matrix exponential. -/
theorem gaussianSource_eq_matrixExponentialIntegral (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (β : ℝ) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.gaussianSource σ (fun i => β * E i) k =
      ∫ t, NormedSpace.exp (((t : ℂ) * Complex.I) • spectralHamiltonian σ E) *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • spectralHamiltonian σ E)
        ∂dllProposalMeasure β := by
  rw [gaussianSource_eq_physicalFilteredProposal,
    physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral]

theorem physicalRealTimeEvolution_eq_spectralFilter (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (t : ℝ) (A : Operator 4) :
    physicalRealTimeEvolution (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) t A =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (fun i j => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (E i - E j) t) A := by
  rw [physicalRealTimeEvolution_eq_bohrSum,
    physicalBohrSum_eq_spectralFilter σ E A (fun ν => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t)]

/-- A population sandwich is the corresponding physical spectral multiplier. -/
theorem population_sandwich_eq_spectralFilter (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (v w : Fin 3 → ℂ)
    (A : Operator 4) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ v * A * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ w =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter σ (fun i j => v i * w j) A := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter_one, mul_one] using
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_filter_population σ v w (fun _ _ => 1) A

/-- The actual physical orbit is conjugation by the literal spectral unitary
used by the invariant-form comparison module. -/
theorem physicalRealTimeEvolution_eq_populationConjugation
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (t : ℝ) (A : Operator 4) :
    physicalRealTimeEvolution (spectralHamiltonian σ E)
      (spectralHamiltonian_isHermitian σ E) t A =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (E i) t) * A *
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population σ (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (E i) t))ᴴ := by
  rw [physicalRealTimeEvolution_eq_spectralFilter]
  symm
  rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population_adjoint, population_sandwich_eq_spectralFilter]
  congr 1
  funext i j
  rw [mul_comm, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase_star_mul]

#print axioms spectralHamiltonian_isHermitian
#print axioms spectralBlock_sum
#print axioms spectralBlock_bohr
#print axioms physicalBohrSum_eq_spectralFilter
#print axioms physicalFilteredProposal_eq_spectralFilter
#print axioms gaussianSource_eq_physicalFilteredProposal
#print axioms gaussianSource_eq_gaussianIntegral
#print axioms gaussianSource_eq_matrixExponentialIntegral
#print axioms physicalRealTimeEvolution_eq_spectralFilter
#print axioms population_sandwich_eq_spectralFilter
#print axioms physicalRealTimeEvolution_eq_populationConjugation

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelPhysicalBridge

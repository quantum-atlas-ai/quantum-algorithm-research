module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingModularBound
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The actual Gaussian filter of a commuting incident Hamiltonian

For a Hermitian involution P and Commute H (P H P), put D = (H-P H P)/2.
The complete physical proposal is exactly P exp(-beta^2 D^2/2).
The proof uses the actual same-H real-time flow and evaluates its matrix
Gaussian integral by a complete finite spectral expansion of D. It does not
postulate a common eigenbasis, a scalar-filter identity, or an integral formula.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

@[reducible] private noncomputable def gaussianIncidentContinuousENorm : ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))

attribute [local instance] gaussianIncidentContinuousENorm

theorem matrixExp_conj_involution_incident
    (H P : Operator D) (z : ℂ) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    NormedSpace.exp (z • H) * P * NormedSpace.exp ((-z) • H) =
      P * NormedSpace.exp ((-2 * z) • incidentHamiltonian H P) := by
  have hu : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have hinv : P⁻¹ = P := Matrix.inv_eq_left_inv hPP
  have he : NormedSpace.exp (z • (P * H * P)) =
      P * NormedSpace.exp (z • H) * P := by
    have hc := Matrix.exp_conj P (z • H) hu
    simpa only [hinv, Matrix.mul_smul, Matrix.smul_mul] using hc
  have hshift : NormedSpace.exp (z • H) * P =
      P * NormedSpace.exp (z • (P * H * P)) := by
    rw [he]
    simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hc : Commute (z • (P * H * P)) ((-z) • H) := by
    change (z • (P * H * P)) * ((-z) • H) = ((-z) • H) * (z • (P * H * P))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hcomm.eq]
    congr 1
    ring
  have hsum : z • (P * H * P) + (-z) • H =
      (-2 * z) • incidentHamiltonian H P := by
    ext i j
    simp only [incidentHamiltonian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hshift, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ hc, hsum]

/-- Exact real-time cancellation of every unaffected Hamiltonian term. -/
theorem physicalRealTimeEvolution_involution_eq_incidentExp
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D)
    (hPP : P * P = 1) (hcomm : Commute H (P * H * P)) (t : ℝ) :
    physicalRealTimeEvolution H hH t P =
      P * NormedSpace.exp ((((-2 * t : ℝ) : ℂ) * Complex.I) •
        incidentHamiltonian H P) := by
  have hn : (((-t : ℝ) : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    push_cast
    ring
  have hc : -2 * ((t : ℂ) * Complex.I) = (((-2 * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [physicalRealTimeEvolution_eq_matrixExp_conj, hn,
    matrixExp_conj_involution_incident H P _ hPP hcomm, hc]

theorem diagonal_eq_sum_diagonal_matUnit (v : Fin D → ℂ) :
    Matrix.diagonal v = ∑ i : Fin D, v i • matUnit i i (1 : ℂ) := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij, ite_and]

/-- Spectral evaluation of the actual exponential of a Hermitian square. -/
theorem matrixExp_real_smul_square_hermSpectral
    (K : Operator D) (hK : K.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (K * K)) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates K hK
        (Matrix.diagonal (fun i => (Real.exp (s * hK.eigenvalues i ^ 2) : ℂ))) := by
  let U := hermUnitary K hK
  let L : Operator D := Matrix.diagonal (fun i => (hK.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := hermUnitary_star_mul K hK
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hu : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU⟩, rfl⟩
  have hi : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hrepr : K = U * L * Uᴴ := hermSpectral_representation K hK
  have hsq : K * K = U *
      Matrix.diagonal (fun i => (hK.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
    calc
      _ = (U * L * Uᴴ) * (U * L * Uᴴ) := congrArg₂ (· * ·) hrepr hrepr
      _ = U * (L * L) * Uᴴ := by rw [conj_mul_conj, hU, Matrix.mul_one]
      _ = _ := by simp only [L, Matrix.diagonal_mul_diagonal, pow_two]
  have hdiag : Matrix.diagonal (fun i => (s : ℂ) * (hK.eigenvalues i : ℂ) ^ 2) =
      (s : ℂ) • Matrix.diagonal (fun i => (hK.eigenvalues i : ℂ) ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hscaled : (s : ℂ) • (K * K) = U *
      Matrix.diagonal (fun i => (s : ℂ) * (hK.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
    rw [hsq, hdiag, Matrix.mul_smul, Matrix.smul_mul]
  rw [hscaled, ← hi, Matrix.exp_conj U _ hu, hi, exp_complex_diagonal]
  have heq : (fun i : Fin D => Complex.exp ((s : ℂ) * (hK.eigenvalues i : ℂ) ^ 2)) =
      (fun i => (Real.exp (s * hK.eigenvalues i ^ 2) : ℂ)) := by
    funext i
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [heq]
  rfl

/-- A full finite expansion of the single matrix exponential, not a Bohr-gap truncation. -/
theorem matrixExp_realTime_eq_finitePhaseSum
    (K : Operator D) (hK : K.IsHermitian) (c t : ℝ) :
    NormedSpace.exp ((((c * t : ℝ) : ℂ) * Complex.I) • K) =
      ∑ i : Fin D, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (c * hK.eigenvalues i) t •
        Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates K hK (matUnit i i (1 : ℂ)) := by
  rw [matrixExp_it_smul_hermSpectral K hK (c * t)]
  change Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates K hK
    (Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hK.eigenvalues i) (c * t))) = _
  rw [diagonal_eq_sum_diagonal_matUnit, hermPhysicalCoordinates_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hermPhysicalCoordinates_smul]
  congr 1
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  congr 1
  push_cast
  ring

/-- Evaluate the actual Gaussian matrix integral, retaining any fixed left factor. -/
theorem integral_gaussian_matrixExp_left
    (P K : Operator D) (hK : K.IsHermitian) (β c : ℝ) :
    (∫ t, P * NormedSpace.exp ((((c * t : ℝ) : ℂ) * Complex.I) • K)
      ∂dllProposalMeasure β) =
      P * NormedSpace.exp (((-(β ^ 2 * c ^ 2) / 8 : ℝ) : ℂ) • (K * K)) := by
  classical
  simp_rw [matrixExp_realTime_eq_finitePhaseSum K hK c, Matrix.mul_sum, Matrix.mul_smul]
  rw [integral_finsetSum _ fun i _ =>
    (dllProposal_bohrPhase_integrable β (c * hK.eigenvalues i)).smul_const
      (P * Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates K hK (matUnit i i (1 : ℂ)))]
  simp_rw [integral_smul_const, integral_dllProposal_bohrPhase]
  rw [matrixExp_real_smul_square_hermSpectral K hK (-(β ^ 2 * c ^ 2) / 8),
    diagonal_eq_sum_diagonal_matUnit, hermPhysicalCoordinates_sum, Matrix.mul_sum]
  simp_rw [hermPhysicalCoordinates_smul, Matrix.mul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  unfold dllGaussianFilter
  congr 1
  ring

/-- The actual complete filtered proposal is the Gaussian of its incident Hamiltonian. -/
theorem physicalFilteredProposal_involution_eq_incidentGaussian
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P =
      P * NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
        (incidentHamiltonian H P * incidentHamiltonian H P)) := by
  rw [physicalFilteredProposal_eq_gaussianIntegral]
  simp_rw [physicalRealTimeEvolution_involution_eq_incidentExp H hH P hPP hcomm]
  have h := integral_gaussian_matrixExp_left P (incidentHamiltonian H P)
    (incidentHamiltonian_isHermitian H P hH hP) β (-2)
  have hc : -(β ^ 2 * (-2 : ℝ) ^ 2) / 8 = -(β ^ 2) / 2 := by ring
  rw [hc] at h
  exact h

/-- Original single-site Pauli proposals supply the involution conditions automatically. -/
theorem physicalFilteredLocalPauli_eq_incidentGaussian
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) *
          incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) :=
  physicalFilteredProposal_involution_eq_incidentGaussian H hH β _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p) hcomm

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

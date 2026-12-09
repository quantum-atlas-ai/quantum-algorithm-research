module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeEvolution
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The actual matrix exponential and the existing spectral Gibbs state

The same Hermitian H and automatic spectral data are used on both sides.
No spectral gap, nondegeneracy, or temperature restriction is assumed.
The matrix exponential is Mathlib's convergent power-series exponential.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem exp_complex_diagonal (v : Fin D → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) =
      Matrix.diagonal (fun i => Complex.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  have h := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin D => ℂ) i)
    (continuous_apply i) v
  change (NormedSpace.exp v) i = NormedSpace.exp (v i) at h
  simpa only [← Complex.exp_eq_exp_ℂ] using h

/-- The power-series exponential of a complex scalar multiple of the actual H. -/
theorem matrixExp_smul_hermSpectral (H : Operator D) (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) = hermUnitary H hH *
      Matrix.diagonal (fun i => Complex.exp (z * (hH.eigenvalues i : ℂ))) *
      (hermUnitary H hH)ᴴ := by
  let U := hermUnitary H hH
  have hU : Uᴴ * U = 1 := hermUnitary_star_mul H hH
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hu : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU⟩, rfl⟩
  have hi : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hdiag : Matrix.diagonal (fun i => z * (hH.eigenvalues i : ℂ)) =
      z • Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hrep : z • H = U *
      Matrix.diagonal (fun i => z * (hH.eigenvalues i : ℂ)) * Uᴴ := by
    calc
      _ = z • (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) :=
        congrArg (fun M : Operator D => z • M) (hermSpectral_representation H hH)
      _ = _ := by rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  rw [hrep, ← hi, Matrix.exp_conj U _ hu, hi, exp_complex_diagonal]

theorem matrixExp_neg_smul_hermSpectral (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) :
    NormedSpace.exp (((-β : ℝ) : ℂ) • H) = hermUnitary H hH *
      Matrix.diagonal (fun i => (Real.exp (-(β * hH.eigenvalues i)) : ℂ)) *
      (hermUnitary H hH)ᴴ := by
  have heq : (fun i : Fin D => Complex.exp (((-β : ℝ) : ℂ) * (hH.eigenvalues i : ℂ))) =
      (fun i => (Real.exp (-(β * hH.eigenvalues i)) : ℂ)) := by
    funext i
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp, neg_mul]
  rw [matrixExp_smul_hermSpectral H hH ((-β : ℝ) : ℂ), heq]

/-- The partition function is exactly the trace of the unnormalized exponential. -/
theorem trace_matrixExp_neg_smul_herm (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) :
    Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)) =
      ((∑ i : Fin D, Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ) := by
  rw [matrixExp_neg_smul_hermSpectral H hH β, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, hermUnitary_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.ofReal_sum]

theorem trace_matrixExp_neg_smul_herm_re_pos [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    0 < (Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H))).re := by
  rw [trace_matrixExp_neg_smul_herm H hH β, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩

theorem gibbsDiag_eq_normalized_exponential_diagonal (lam : Fin D → ℝ) (β : ℝ) :
    gibbsDiag lam β = ((∑ i : Fin D, Real.exp (-(β * lam i)) : ℝ) : ℂ)⁻¹ •
      Matrix.diagonal (fun i => (Real.exp (-(β * lam i)) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gibbsDiag, div_eq_mul_inv, mul_comm]
  · simp [gibbsDiag, hij]

/-- The existing Gibbs object equals exp(-beta H) divided by its actual trace. -/
theorem hermGibbs_eq_normalized_matrixExp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) :
    hermGibbs H hH β =
      (Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)))⁻¹ •
        NormedSpace.exp (((-β : ℝ) : ℂ) • H) := by
  rw [trace_matrixExp_neg_smul_herm H hH β, matrixExp_neg_smul_hermSpectral H hH β]
  change hermUnitary H hH * gibbsDiag hH.eigenvalues β * (hermUnitary H hH)ᴴ = _
  rw [gibbsDiag_eq_normalized_exponential_diagonal, Matrix.mul_smul, Matrix.smul_mul]

/-- The same spectral time phases are the actual matrix exponential of `i t H`. -/
theorem matrixExp_it_smul_hermSpectral (H : Operator D) (hH : H.IsHermitian)
    (t : ℝ) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • H) = hermUnitary H hH *
      Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i) t) *
      (hermUnitary H hH)ᴴ := by
  have heq : (fun i : Fin D => Complex.exp
      (((t : ℂ) * Complex.I) * (hH.eigenvalues i : ℂ))) =
      (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i) t) := by
    funext i
    unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
    congr 1
    push_cast
    ring
  rw [matrixExp_smul_hermSpectral H hH ((t : ℂ) * Complex.I), heq]

theorem bohrEvolution_eq_diagonal_conj (lam : Fin D → ℝ) (t : ℝ)
    (X : Operator D) :
    bohrEvolution lam t X = Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i) t) *
      X * Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i) (-t)) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, bohrEvolution]
  rw [← bohrPhase_mul_neg_time (lam i) (lam j) t]
  ring

/-- The physical flow is conjugation by the power-series matrix exponential. -/
theorem physicalRealTimeEvolution_eq_matrixExp_conj
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (X : Operator D) :
    physicalRealTimeEvolution H hH t X =
      NormedSpace.exp (((t : ℂ) * Complex.I) • H) * X *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) := by
  rw [matrixExp_it_smul_hermSpectral H hH t, matrixExp_it_smul_hermSpectral H hH (-t)]
  unfold physicalRealTimeEvolution
  rw [bohrEvolution_eq_diagonal_conj]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_assoc]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

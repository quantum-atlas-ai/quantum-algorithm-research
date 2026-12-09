module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Physical imaginary-time multipliers in the same Gibbs norm

The existing quarter-Gibbs conjugates equal the actual matrix-exponential
conjugations at imaginary times minus and plus beta/4. The resulting KMS
multiplier estimates have no dimension factor and retain the actual total H.
No locality bound on either exponential conjugation is assumed or claimed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- The real scalar version of the actual Hermitian matrix exponential. -/
theorem matrixExp_real_smul_hermSpectral
    (H : Operator D) (hH : H.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • H) = hermUnitary H hH *
      Matrix.diagonal (fun i => (Real.exp (s * hH.eigenvalues i) : ℂ)) *
      (hermUnitary H hH)ᴴ := by
  simpa only [neg_neg, neg_mul] using matrixExp_neg_smul_hermSpectral H hH (-s)

private theorem sum_matUnit_entries (A : Operator D) :
    (∑ a : Fin D × Fin D, matUnit a.1 a.2 (A a.1 a.2)) = A := by
  simpa only [fullMatrixUnitFamily, matrixUnitBohrFamily, smul_matUnit_one] using
    sum_fullMatrixUnitFamily A

theorem sharp_gibbsDiag_eq_exponential_conj (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) :
    sharp (gibbsDiag lam β) A =
      Matrix.diagonal (fun i => (Real.exp ((-β / 4) * lam i) : ℂ)) * A *
        Matrix.diagonal (fun i => (Real.exp ((β / 4) * lam i) : ℂ)) := by
  classical
  let L : Operator D := Matrix.diagonal (fun i => (Real.exp ((-β / 4) * lam i) : ℂ))
  let R : Operator D := Matrix.diagonal (fun i => (Real.exp ((β / 4) * lam i) : ℂ))
  have hb (i j : Fin D) (c : ℂ) :
      sharp (gibbsDiag lam β) (matUnit i j c) = L * matUnit i j c * R := by
    rw [sharp_matUnit]
    dsimp only [L, R]
    rw [diagonal_mul_matUnit, Matrix.smul_mul, matUnit_mul_diagonal, smul_smul]
    have he : Real.exp (-(β * (lam i - lam j)) / 4) =
        Real.exp ((-β / 4) * lam i) * Real.exp ((β / 4) * lam j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he, Complex.ofReal_mul]
  calc
    _ = sharp (gibbsDiag lam β)
        (∑ a : Fin D × Fin D, matUnit a.1 a.2 (A a.1 a.2)) := by
      rw [sum_matUnit_entries]
    _ = ∑ a : Fin D × Fin D,
        sharp (gibbsDiag lam β) (matUnit a.1 a.2 (A a.1 a.2)) := by
      simp only [sharp, Matrix.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin D × Fin D, L * matUnit a.1 a.2 (A a.1 a.2) * R := by
      apply Finset.sum_congr rfl
      intro a _
      exact hb a.1 a.2 _
    _ = _ := by rw [← Finset.sum_mul, ← Matrix.mul_sum, sum_matUnit_entries]

theorem flat_gibbsDiag_eq_exponential_conj (lam : Fin D → ℝ) (β : ℝ)
    (A : Operator D) :
    flat (gibbsDiag lam β) A =
      Matrix.diagonal (fun i => (Real.exp ((β / 4) * lam i) : ℂ)) * A *
        Matrix.diagonal (fun i => (Real.exp ((-β / 4) * lam i) : ℂ)) := by
  classical
  let L : Operator D := Matrix.diagonal (fun i => (Real.exp ((β / 4) * lam i) : ℂ))
  let R : Operator D := Matrix.diagonal (fun i => (Real.exp ((-β / 4) * lam i) : ℂ))
  have hb (i j : Fin D) (c : ℂ) :
      flat (gibbsDiag lam β) (matUnit i j c) = L * matUnit i j c * R := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.flat_matUnit]
    dsimp only [L, R]
    rw [diagonal_mul_matUnit, Matrix.smul_mul, matUnit_mul_diagonal, smul_smul]
    have he : Real.exp (β * (lam i - lam j) / 4) =
        Real.exp ((β / 4) * lam i) * Real.exp ((-β / 4) * lam j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he, Complex.ofReal_mul]
  calc
    _ = flat (gibbsDiag lam β)
        (∑ a : Fin D × Fin D, matUnit a.1 a.2 (A a.1 a.2)) := by
      rw [sum_matUnit_entries]
    _ = ∑ a : Fin D × Fin D,
        flat (gibbsDiag lam β) (matUnit a.1 a.2 (A a.1 a.2)) := by
      simp only [flat, Matrix.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin D × Fin D, L * matUnit a.1 a.2 (A a.1 a.2) * R := by
      apply Finset.sum_congr rfl
      intro a _
      exact hb a.1 a.2 _
    _ = _ := by rw [← Finset.sum_mul, ← Matrix.mul_sum, sum_matUnit_entries]

/-- The negative imaginary-time conjugation of the actual total H. -/
theorem sharp_hermGibbs_eq_matrixExp_conj
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    sharp (hermGibbs H hH β) A =
      NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) := by
  have h := sharp_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) (hermUnitary_star_mul H hH)
    (gibbsDiag_nonneg hH.eigenvalues β) (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  change sharp (hermGibbs H hH β)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) = _ at h
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] at h
  rw [h, sharp_gibbsDiag_eq_exponential_conj,
    matrixExp_real_smul_hermSpectral H hH (-β / 4),
    matrixExp_real_smul_hermSpectral H hH (β / 4)]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_assoc]

/-- The positive imaginary-time conjugation is needed for right multiplication. -/
theorem flat_hermGibbs_eq_matrixExp_conj
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    flat (hermGibbs H hH β) A =
      NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) := by
  have h := flat_unitary_conj (hermUnitary H hH) (gibbsDiag hH.eigenvalues β)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) (hermUnitary_star_mul H hH)
    (gibbsDiag_nonneg hH.eigenvalues β) (fourthRoot_isUnit (Qatlib.Concepts.GibbsSource.SourceForms.gibbsDiag_posDef _ _))
  change flat (hermGibbs H hH β)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) = _ at h
  rw [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] at h
  rw [h, flat_gibbsDiag_eq_exponential_conj,
    matrixExp_real_smul_hermSpectral H hH (β / 4),
    matrixExp_real_smul_hermSpectral H hH (-β / 4)]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_assoc]

section InducedOperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Physical weighted left multiplication, in the same actual Gibbs state. -/
theorem kmsNorm_hermGibbs_mul_left_le_matrixExp
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (A * Y) ≤
      ‖NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)‖ *
      kmsNorm (hermGibbs H hH β) Y := by
  have h := kmsNorm_mul_left_le_sharp (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) A Y
  rw [sharp_hermGibbs_eq_matrixExp_conj] at h
  exact h

/-- Physical weighted right multiplication uses the opposite imaginary time. -/
theorem kmsNorm_hermGibbs_mul_right_le_matrixExp
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (Y * A) ≤
      ‖NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H)‖ *
      kmsNorm (hermGibbs H hH β) Y := by
  have h := kmsNorm_mul_right_le_flat (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) A Y
  rw [flat_hermGibbs_eq_matrixExp_conj] at h
  exact h

/-- Hermitian proposals have one actual exponential multiplier and the sharp factor two. -/
theorem kmsNorm_hermGibbs_commutator_le_matrixExp
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A Y : Operator D) (hA : A.IsHermitian) :
    kmsNorm (hermGibbs H hH β) (A * Y - Y * A) ≤
      2 * ‖NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)‖ *
      kmsNorm (hermGibbs H hH β) Y := by
  have h := kmsNorm_commutator_le_sharp_of_isHermitian
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) A Y hA
  rw [sharp_hermGibbs_eq_matrixExp_conj] at h
  exact h

end InducedOperatorNorm

end QuantumAlgorithmResearch.GibbsParentHamiltonian

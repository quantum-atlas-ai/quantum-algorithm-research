import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
/-! A zero-frequency density component coupled to its accumulated integral.
The coordinate order is `(density component, integral)`.  The example rejects
the diagonal factorization required by one existing ODE interface; it does
not assert that other ODE or history-state algorithms are impossible. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open Matrix

noncomputable def augmentedZeroMode : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem augmented_zero_mode_ne_zero : augmentedZeroMode ≠ 0 := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [augmentedZeroMode] at hentry

theorem augmented_zero_mode_square : augmentedZeroMode * augmentedZeroMode = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [augmentedZeroMode, Matrix.mul_apply, Fin.sum_univ_two]

/-- This actual zero-mode block admits no diagonal similarity certificate,
even when both inverse identities are supplied explicitly. -/
theorem augmented_zero_mode_not_diagonalizable :
    ¬ ∃ V D : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, i ≠ j → D i j = 0) ∧
      augmentedZeroMode = V * D * V⁻¹ ∧
      V * V⁻¹ = 1 ∧ V⁻¹ * V = 1 := by
  rintro ⟨V, D, hdiag, hA, hright, hleft⟩
  have hconj : D = V⁻¹ * augmentedZeroMode * V := by
    calc
      D = 1 * D * 1 := by simp
      _ = (V⁻¹ * V) * D * (V⁻¹ * V) := by rw [hleft]
      _ = V⁻¹ * (V * D * V⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = V⁻¹ * augmentedZeroMode * V := by rw [← hA]
  have hsq : D * D = 0 := by
    calc
      D * D = (V⁻¹ * augmentedZeroMode * V) *
          (V⁻¹ * augmentedZeroMode * V) := by rw [hconj]
      _ = V⁻¹ * augmentedZeroMode * (V * V⁻¹) * augmentedZeroMode * V := by
        simp only [Matrix.mul_assoc]
      _ = V⁻¹ * (augmentedZeroMode * augmentedZeroMode) * V := by
        rw [hright]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [augmented_zero_mode_square]; simp
  have hdiagonal : D = Matrix.diagonal (fun i => D i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, hdiag i j hij]
  have hentries : ∀ i : Fin 2, D i i = 0 := by
    intro i
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) hsq
    rw [hdiagonal, Matrix.diagonal_mul_diagonal] at hentry
    have hprod : D i i * D i i = 0 := by simpa using hentry
    exact (mul_eq_zero.mp hprod).elim id id
  have hzero : D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      exact hentries i
    · exact hdiag i j hij
  apply augmented_zero_mode_ne_zero
  rw [hA, hzero]
  simp

end QuantumAlgorithmResearch.DenseHistory

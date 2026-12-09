import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinates
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Complete two-dimensional periodic Q1 frames and the constant-mode Green matrix

The tensor matrices use every node and every Fourier frequency of the same
`N × N` grid. The energy symbol vanishes exactly at `(0,0)`. Its spectral
reciprocal retains all other modes and satisfies the mean-zero inverse and
Penrose identities, without a spectral-gap premise or an ordinary inverse of
the singular stiffness. The raw dual-load Green representation is distinct
from a raw nodal Euclidean pseudoinverse.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- The complete energy matrix is exactly the Kronecker sum of the two actual
one-dimensional physical energy matrices. -/
theorem q1_periodic_energy_2d_kronecker (N : ℕ) :
    q1PeriodicEnergy2D N =
      q1PeriodicEnergy N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) +
        (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ q1PeriodicEnergy N := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [q1PeriodicEnergy2D, q1PeriodicEnergySymbol2D, q1PeriodicEnergy, hik, hjl]

/-- Physical mass orthonormality of the complete two-dimensional synthesis. -/
theorem q1_periodic_tensor_mass (N : ℕ) [NeZero N] :
    (q1PeriodicFrame2D N)ᴴ * q1PeriodicMass2D N * q1PeriodicFrame2D N = 1 := by
  simp only [q1PeriodicFrame2D, q1PeriodicMass2D, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, q1_periodic_frame_mass, Matrix.one_kronecker_one]

/-- The actual full-grid generalized stiffness action, not merely compression. -/
theorem q1_periodic_tensor_invariant (N : ℕ) [NeZero N] :
    q1PeriodicStiffness2D N * q1PeriodicFrame2D N =
      q1PeriodicMass2D N * q1PeriodicFrame2D N * q1PeriodicEnergy2D N := by
  rw [q1_periodic_energy_2d_kronecker]
  simp only [q1PeriodicStiffness2D, q1PeriodicMass2D, q1PeriodicFrame2D,
    Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    q1_periodic_frame_invariant, Matrix.mul_one]

/-- The assembled tensor stiffness is the complete diagonal physical energy. -/
theorem q1_periodic_tensor_stiffness (N : ℕ) [NeZero N] :
    (q1PeriodicFrame2D N)ᴴ * q1PeriodicStiffness2D N * q1PeriodicFrame2D N =
      q1PeriodicEnergy2D N := by
  rw [Matrix.mul_assoc, q1_periodic_tensor_invariant]
  simp only [← Matrix.mul_assoc]
  rw [q1_periodic_tensor_mass, Matrix.one_mul]

/-- Reconstruction of every raw nodal vector through the actual mass dual. -/
theorem q1_periodic_tensor_complete (N : ℕ) [NeZero N] :
    q1PeriodicFrame2D N * (q1PeriodicFrame2D N)ᴴ * q1PeriodicMass2D N = 1 := by
  have h := mul_eq_one_comm.mp (q1_periodic_tensor_mass N)
  simpa only [Matrix.mul_assoc] using h

/-- The genuine constant frequency has zero one-dimensional stiffness energy. -/
theorem q1_periodic_energy_zero (N : ℕ) [NeZero N] :
    q1PeriodicEnergySymbol N 0 = 0 := by
  simp [q1PeriodicEnergySymbol, q1Lambda, q1PeriodicCos, q1PeriodicAngle]

/-- Every nonconstant actual frequency has strictly positive energy. This uses
its integer label and the proved strict alias-cosine bound, not a gap promise. -/
theorem q1_periodic_energy_pos (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    0 < q1PeriodicEnergySymbol N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hc : q1PeriodicCos N k < 1 := by
    rw [q1_alias_cos_coarse]
    nlinarith [q1_alias_cos_sq_lt_one N k hk]
  have hd : 0 < 2 + q1PeriodicCos N k := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle N k)
    unfold q1PeriodicCos
    linarith
  unfold q1PeriodicEnergySymbol q1Lambda
  exact mul_pos (sq_pos_of_pos hN)
    (div_pos (mul_pos (by norm_num) (sub_pos.mpr hc)) hd)

/-- Nonnegativity also includes the one constant mode. -/
theorem q1_periodic_energy_nonneg (N : ℕ) [NeZero N] (k : Fin N) :
    0 ≤ q1PeriodicEnergySymbol N k := by
  by_cases hk : k = 0
  · simp [hk, q1_periodic_energy_zero]
  · exact (q1_periodic_energy_pos N k hk).le

/-- The complete one-dimensional energy has precisely the expected zero label. -/
theorem q1_periodic_energy_eq_zero_iff (N : ℕ) [NeZero N] (k : Fin N) :
    q1PeriodicEnergySymbol N k = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    exact (ne_of_gt (q1_periodic_energy_pos N k hk)) h
  · rintro rfl
    exact q1_periodic_energy_zero N

/-- The single constant tensor frequency has zero energy. -/
theorem q1_periodic_energy_2d_zero (N : ℕ) [NeZero N] :
    q1PeriodicEnergySymbol2D N (0, 0) = 0 := by
  simp [q1PeriodicEnergySymbol2D, q1_periodic_energy_zero]

/-- All nonconstant tensor frequencies have positive energy in this same grid. -/
theorem q1_periodic_energy_2d_pos (N : ℕ) [NeZero N] (k : Fin N × Fin N)
    (hk : k ≠ (0, 0)) : 0 < q1PeriodicEnergySymbol2D N k := by
  have h : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_cases h1 : k.1 = 0
    · right
      intro h2
      exact hk (Prod.ext h1 h2)
    · exact Or.inl h1
  unfold q1PeriodicEnergySymbol2D
  rcases h with h1 | h2
  · exact add_pos_of_pos_of_nonneg (q1_periodic_energy_pos N k.1 h1)
      (q1_periodic_energy_nonneg N k.2)
  · exact add_pos_of_nonneg_of_pos (q1_periodic_energy_nonneg N k.1)
      (q1_periodic_energy_pos N k.2 h2)

/-- No nonconstant frequency is silently deleted from the complete spectrum. -/
theorem q1_periodic_energy_2d_eq_zero_iff (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : q1PeriodicEnergySymbol2D N k = 0 ↔ k = (0, 0) := by
  constructor
  · intro h
    by_contra hk
    exact (ne_of_gt (q1_periodic_energy_2d_pos N k hk)) h
  · rintro rfl
    exact q1_periodic_energy_2d_zero N

/-- Complete physical-coordinate mean-zero inverse and Penrose certificate.
Only `(0,0)` is annihilated; every other actual grid frequency is inverted. -/
theorem q1_periodic_energy_green_2d (N : ℕ) [NeZero N] :
    q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N = q1PeriodicMeanZero2D N ∧
    q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N = q1PeriodicMeanZero2D N ∧
    q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N =
      q1PeriodicEnergy2D N ∧
    q1PeriodicEnergyGreen2D N * q1PeriodicEnergy2D N * q1PeriodicEnergyGreen2D N =
      q1PeriodicEnergyGreen2D N ∧
    (q1PeriodicEnergyGreen2D N)ᴴ = q1PeriodicEnergyGreen2D N ∧
    (q1PeriodicMeanZero2D N)ᴴ = q1PeriodicMeanZero2D N := by
  unfold q1PeriodicEnergy2D q1PeriodicEnergyGreen2D q1PeriodicMeanZero2D
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
  repeat' constructor
  all_goals
    congr 1
    funext k
    by_cases hk : k = (0, 0)
    · simp [hk, q1_periodic_energy_2d_zero]
    · have he : (q1PeriodicEnergySymbol2D N k : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (q1_periodic_energy_2d_pos N k hk))
      simp [hk, he]

end QuantumAlgorithmResearch.RitzQuantumAccess

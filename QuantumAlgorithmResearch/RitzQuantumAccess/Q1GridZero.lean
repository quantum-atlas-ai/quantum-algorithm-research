import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridData
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# The actual periodic Q1 zero coarse-frequency block

For the four-node grid in each direction, the physical mass-orthonormal zero
alias frame retains three nonconstant modes. Its spectral inverse on the
mean-zero subspace is explicit; it is not the ordinary inverse of a singular
matrix. The scalar diffusion coefficient here is one.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- Galerkin consistency includes the two-node coarse grid, whose two cyclic
neighbors coincide and must both be counted. -/
theorem q1_grid_galerkin_four :
    (q1GridInterpolation 2)ᴴ * q1GridMass 4 * q1GridInterpolation 2 = q1GridMass 2 ∧
    (q1GridInterpolation 2)ᴴ * q1GridStiffness 4 * q1GridInterpolation 2 =
      q1GridStiffness 2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [q1GridInterpolation, q1GridMass, q1GridStiffness,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      map_ofNat]

set_option maxHeartbeats 2000000 in
/-- Full raw-matrix Galerkin consistency for the eight-to-four-node pair. -/
theorem q1_grid_galerkin_eight :
    (q1GridInterpolation 4)ᴴ * q1GridMass 8 * q1GridInterpolation 4 = q1GridMass 4 ∧
    (q1GridInterpolation 4)ᴴ * q1GridStiffness 8 * q1GridInterpolation 4 =
      q1GridStiffness 4 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [q1GridInterpolation, q1GridMass, q1GridStiffness,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      map_ofNat]

/-- Constant and alternating modes, normalized in the actual mass inner product. -/
noncomputable def q1ZeroGridFrame : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, (Real.sqrt 3 : ℂ); 1, -(Real.sqrt 3 : ℂ);
     1, (Real.sqrt 3 : ℂ); 1, -(Real.sqrt 3 : ℂ)]

/-- The zero alias frame is mass-orthonormal, not nodal Euclidean-orthonormal. -/
theorem q1_zero_grid_mass :
    q1ZeroGridFrameᴴ * q1GridMass 4 * q1ZeroGridFrame = 1 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1ZeroGridFrame, q1GridMass, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ] <;>
    ring_nf
  all_goals norm_num [hs]

/-- The two actual zero-alias stiffness eigenvalues at `h=1/4`. -/
theorem q1_zero_grid_stiffness :
    q1ZeroGridFrameᴴ * q1GridStiffness 4 * q1ZeroGridFrame =
      Matrix.diagonal ![0, 192] := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1ZeroGridFrame, q1GridStiffness, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ] <;>
    ring_nf
  all_goals norm_num [hs]

/-- The two columns span a genuine generalized-eigenvector subspace of the raw
stiffness/mass pair, not merely a compression with the desired entries. -/
theorem q1_zero_grid_invariant :
    q1GridStiffness 4 * q1ZeroGridFrame =
      q1GridMass 4 * q1ZeroGridFrame * Matrix.diagonal (![0, 192] : Fin 2 → ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1GridStiffness, q1GridMass, q1ZeroGridFrame,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring

/-- The coarse constant really interpolates to the first column of this frame. -/
theorem q1_zero_grid_coarse_constant :
    q1GridInterpolation 2 *ᵥ (fun _ : Fin 2 => (1 : ℂ)) =
      fun i => q1ZeroGridFrame i 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> norm_num [q1GridInterpolation, q1ZeroGridFrame]

/-- Tensor-product physical mass matrix of the actual four-by-four nodal grid. -/
noncomputable def q1ZeroGridMass2D : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  q1GridMass 4 ⊗ₖ q1GridMass 4

/-- Tensor-product Q1 stiffness, not a prescribed diagonal spectral model. -/
noncomputable def q1ZeroGridStiffness2D : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  q1GridStiffness 4 ⊗ₖ q1GridMass 4 + q1GridMass 4 ⊗ₖ q1GridStiffness 4

/-- The four zero-coarse-frequency aliases in physical mass coordinates. -/
noncomputable def q1ZeroGridFrame2D : Matrix (Fin 4 × Fin 4) (Fin 2 × Fin 2) ℂ :=
  q1ZeroGridFrame ⊗ₖ q1ZeroGridFrame

/-- Actual stiffness compressed to the mass-orthonormal alias frame. -/
noncomputable def q1ZeroGridOperator : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  q1ZeroGridFrame2Dᴴ * q1ZeroGridStiffness2D * q1ZeroGridFrame2D

/-- Spectral reciprocal on the three nonconstant modes; zero on the constant. -/
noncomputable def q1ZeroGridPseudoinverse : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun k => if k = (0, 0) then 0 else if k = (1, 1) then 1/384 else 1/192

/-- Mean-zero projection within this alias block. -/
def q1ZeroGridMeanZero : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun k => if k = (0, 0) then 0 else 1

/-- The tensor frame is genuinely orthonormal for the assembled physical mass. -/
theorem q1_zero_grid_mass_2d :
    q1ZeroGridFrame2Dᴴ * q1ZeroGridMass2D * q1ZeroGridFrame2D = 1 := by
  simp only [q1ZeroGridFrame2D, q1ZeroGridMass2D, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, q1_zero_grid_mass, Matrix.one_kronecker_one]

/-- All four eigenvalues, retaining the three nonconstant modes of the zero block. -/
theorem q1_zero_grid_operator :
    q1ZeroGridOperator = Matrix.diagonal
      (fun k : Fin 2 × Fin 2 => (![0, 192] : Fin 2 → ℂ) k.1 + ![0, 192] k.2) := by
  unfold q1ZeroGridOperator q1ZeroGridFrame2D q1ZeroGridStiffness2D
  simp only [Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, q1_zero_grid_mass, q1_zero_grid_stiffness]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.kronecker_apply, Matrix.diagonal_apply]

/-- Two-sided mean-zero inverse and all four finite-dimensional Penrose conditions.
The singular constant mode is explicitly annihilated, not removed with its aliases. -/
theorem q1_zero_grid_pseudoinverse :
    q1ZeroGridOperator * q1ZeroGridPseudoinverse = q1ZeroGridMeanZero ∧
    q1ZeroGridPseudoinverse * q1ZeroGridOperator = q1ZeroGridMeanZero ∧
    q1ZeroGridOperator * q1ZeroGridPseudoinverse * q1ZeroGridOperator = q1ZeroGridOperator ∧
    q1ZeroGridPseudoinverse * q1ZeroGridOperator * q1ZeroGridPseudoinverse =
      q1ZeroGridPseudoinverse ∧
    q1ZeroGridPseudoinverseᴴ = q1ZeroGridPseudoinverse ∧
    q1ZeroGridMeanZeroᴴ = q1ZeroGridMeanZero := by
  rw [q1_zero_grid_operator]
  unfold q1ZeroGridPseudoinverse q1ZeroGridMeanZero
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
  repeat' constructor
  all_goals
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.diagonal_apply]

/-- Generalized-eigenvector invariance of the actual two-dimensional zero alias.
This is stronger than the compression identity alone. -/
theorem q1_zero_grid_invariant_2d :
    q1ZeroGridStiffness2D * q1ZeroGridFrame2D =
      q1ZeroGridMass2D * q1ZeroGridFrame2D * q1ZeroGridOperator := by
  have hA : q1ZeroGridOperator =
      (Matrix.diagonal ![0,192] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.diagonal ![0,192] := by
    rw [q1_zero_grid_operator]
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.kronecker_apply, Matrix.diagonal_apply]
  rw [hA]
  simp only [q1ZeroGridStiffness2D, q1ZeroGridMass2D, q1ZeroGridFrame2D,
    Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    q1_zero_grid_invariant, Matrix.mul_one]

end QuantumAlgorithmResearch.RitzQuantumAccess

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductAnchorSpectralWitness
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! # A product-ground cell with three entangled excited eigenstates
Columns of U are its energy eigenbasis in computational coordinates. The two
generators below are the genuine X⊗I and I⊗X in those coordinates and carry
the exact DLL Gaussian at the four energies 0,1,2,3. A nonzero degree-26
minor certifies the three columns adjoining the anchored vacuum. -/
open Matrix
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

set_option maxHeartbeats 1000000

noncomputable def anchorCellBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => match i.val,j.val with
  | 0,0 => 1
  | 1,1 => 6/7
  | 1,2 => -2/7
  | 1,3 => -3/7
  | 2,1 => -2/7
  | 2,2 => 3/7
  | 2,3 => -6/7
  | 3,1 => -3/7
  | 3,2 => -6/7
  | 3,3 => -2/7
  | _,_ => 0

def anchorXLeft : Matrix (Fin 4) (Fin 4) ℝ := fun i j => match i.val,j.val with
  | 0,2 => 1
  | 1,3 => 1
  | 2,0 => 1
  | 3,1 => 1
  | _,_ => 0
def anchorXRight : Matrix (Fin 4) (Fin 4) ℝ := fun i j => match i.val,j.val with
  | 0,1 => 1
  | 1,0 => 1
  | 2,3 => 1
  | 3,2 => 1
  | _,_ => 0

noncomputable def anchorCellFiltered (u : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  u ^ ((i.val-j.val+(j.val-i.val))^2) * (anchorCellBasis.transpose * P * anchorCellBasis) i j

theorem anchorCellBasis_orthogonal : anchorCellBasis.transpose * anchorCellBasis = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [anchorCellBasis, Matrix.mul_apply,
    Fin.sum_univ_four,Matrix.one_apply,Matrix.transpose_apply]

theorem anchorCellMask_gaussian (β : ℝ) (i j : Fin 4) :
    dllGaussianFilter β ((i.val:ℝ)-j.val) =
      Real.exp (-(β^2)/8) ^ ((i.val-j.val+(j.val-i.val))^2) := by
  rw [← Real.exp_nat_mul]; unfold dllGaussianFilter; congr 1
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

private noncomputable def anchorCellLeft (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => match i.val,j.val with
  | 0,1 => -2*u/7
  | 0,2 => 3*u^4/7
  | 0,3 => -6*u^9/7
  | 1,0 => -2*u/7
  | 1,1 => -36/49
  | 1,2 => -30*u/49
  | 1,3 => -3*u^4/49
  | 2,0 => 3*u^4/7
  | 2,1 => -30*u/49
  | 2,2 => 24/49
  | 2,3 => 22*u/49
  | 3,0 => -6*u^9/7
  | 3,1 => -3*u^4/49
  | 3,2 => 22*u/49
  | 3,3 => 12/49
  | _,_ => 0

private noncomputable def anchorCellRight (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => match i.val,j.val with
  | 0,1 => 6*u/7
  | 0,2 => -2*u^4/7
  | 0,3 => -3*u^9/7
  | 1,0 => 6*u/7
  | 1,1 => 12/49
  | 1,2 => 3*u/49
  | 1,3 => 22*u^4/49
  | 2,0 => -2*u^4/7
  | 2,1 => 3*u/49
  | 2,2 => -36/49
  | 2,3 => 30*u/49
  | 3,0 => -3*u^9/7
  | 3,1 => 22*u^4/49
  | 3,2 => 30*u/49
  | 3,3 => 24/49
  | _,_ => 0

private theorem anchorCellLeft_eq (u : ℝ) :
    anchorCellFiltered u anchorXLeft = anchorCellLeft u := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [anchorCellFiltered,anchorCellBasis,
    anchorXLeft,anchorCellLeft,Matrix.mul_apply,Fin.sum_univ_four,Fin.isValue,Matrix.transpose_apply] <;> ring

private theorem anchorCellRight_eq (u : ℝ) :
    anchorCellFiltered u anchorXRight = anchorCellRight u := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [anchorCellFiltered,anchorCellBasis,
    anchorXRight,anchorCellRight,Matrix.mul_apply,Fin.sum_univ_four,Fin.isValue,Matrix.transpose_apply] <;> ring

/-- After projecting the first coordinate away, these are exactly the columns
Q_left|00>, Q_right|00>, Q_left Q_right|00>. -/
noncomputable def anchorCellMinor (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match j.val with
  | 0 => anchorCellFiltered u anchorXLeft i.succ 0
  | 1 => anchorCellFiltered u anchorXRight i.succ 0
  | _ => (anchorCellFiltered u anchorXLeft * anchorCellFiltered u anchorXRight) i.succ 0

theorem anchorCellMinor_det (u : ℝ) :
    (anchorCellMinor u).det = u^10/2401 *
      (124+1080*u^2+1008*u^4-180*u^8+396*u^10-27*u^16) := by
  rw [Matrix.det_fin_three]
  norm_num [anchorCellMinor,anchorCellLeft_eq,anchorCellRight_eq,anchorCellLeft,anchorCellRight,
    Matrix.mul_apply,Fin.sum_univ_four,Fin.isValue,Matrix.transpose_apply]
  ring

theorem anchorCellMinor_det_lower {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    124*u^10/2401 ≤ (anchorCellMinor u).det := by
  rw [anchorCellMinor_det]
  have h8 : u^8 ≤ u^2 := pow_le_pow_of_le_one hu hu1 (by decide)
  have h16 : u^16 ≤ u^10 := pow_le_pow_of_le_one hu hu1 (by decide)
  have hb : 124 ≤ 124+1080*u^2+1008*u^4-180*u^8+396*u^10-27*u^16 := by
    nlinarith only [h8,h16,sq_nonneg u,pow_nonneg hu 4,pow_nonneg hu 10]
  nlinarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hu 10)]

theorem anchorCellMinor_physical_pos (β : ℝ) :
    0 < (anchorCellMinor (Real.exp (-(β^2)/8))).det := by
  exact lt_of_lt_of_le (by positivity) (anchorCellMinor_det_lower (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg β])))

#print axioms anchorCellMinor_physical_pos
end QuantumAlgorithmResearch.GibbsParentHamiltonian

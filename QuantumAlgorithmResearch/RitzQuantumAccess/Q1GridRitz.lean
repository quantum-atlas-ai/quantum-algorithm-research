import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GridSchur
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Actual Ritz inverse difference for the selected nested Q1 subspaces

The fine space is the four-dimensional physical mass-orthonormal alias space
of the 8×8 nodal grid. The coarse space is its actual interpolated frequency
`(1,1)` column. This is a genuine nested pair, not the entire fine/coarse grid.
In particular, this module does not invert the singular 64×64 nodal stiffness
or assert an all-frequency completeness theorem.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

/-- The three detail-coordinate inclusion columns. -/
def q1Grid8DetailInclusion : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun i j =>
  if i = q1DetailIndex j then 1 else 0

/-- Lift of the actual coarse inverse, whose stiffness is `96`. -/
noncomputable def q1Grid8CoarseInverse : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = (0,0) then 1/96 else 0

/-- Actual Ritz lift after solving the one-dimensional coarse equation. -/
noncomputable def q1Grid8RitzLift : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun i j =>
  if i = (0,0) then -q1Grid8Operator (0,0) (q1DetailIndex j) / 96
  else q1Grid8DetailInclusion i j

/-- The actual grid block is Hermitian; no symmetry certificate is assumed. -/
theorem q1_grid8_operator_adjoint : q1Grid8Operatorᴴ = q1Grid8Operator := by
  rw [q1_grid8_operator]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [q1RotatedSymbol, Matrix.conjTranspose_apply] <;> ring

/-- Multiplication by the true stiffness kills the coarse part of the Ritz lift. -/
theorem q1_grid8_ritz_lift_equation :
    q1Grid8Operator * q1Grid8RitzLift = q1Grid8DetailInclusion * q1Grid8Schur := by
  ext ⟨i,j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, q1Grid8RitzLift, q1Grid8DetailInclusion,
      q1Grid8Schur, q1DetailIndex, q1_grid8_coarse_entry,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Coarse solve and adjoint detail lift partition the identity for this real grid. -/
theorem q1_grid8_ritz_partition :
    q1Grid8Operator * q1Grid8CoarseInverse +
      q1Grid8DetailInclusion * q1Grid8RitzLiftᴴ = 1 := by
  have hs (i j : Fin 2 × Fin 2) : star (q1Grid8Operator i j) = q1Grid8Operator j i := by
    exact congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => A j i)
      q1_grid8_operator_adjoint
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three, q1Grid8RitzLift,
      q1Grid8DetailInclusion, q1Grid8CoarseInverse, q1DetailIndex,
      q1_grid8_coarse_entry, hs, map_ofNat,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The genuine inverse difference for the selected physical nested spaces.
The actual full alias inverse is obtained from a constructed right inverse,
not supplied as an assumption. -/
theorem q1_grid8_ritz_inverse_difference :
    q1Grid8Operator⁻¹ - q1Grid8CoarseInverse =
      q1Grid8RitzLift * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ := by
  have hright : q1Grid8Operator * (q1Grid8CoarseInverse +
      q1Grid8RitzLift * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ) = 1 := by
    calc
      _ = q1Grid8Operator * q1Grid8CoarseInverse +
          (q1Grid8Operator * q1Grid8RitzLift) * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = q1Grid8Operator * q1Grid8CoarseInverse +
          (q1Grid8DetailInclusion * q1Grid8Schur) * q1Grid8Schur⁻¹ * q1Grid8RitzLiftᴴ := by
        rw [q1_grid8_ritz_lift_equation]
      _ = q1Grid8Operator * q1Grid8CoarseInverse +
          q1Grid8DetailInclusion * q1Grid8RitzLiftᴴ := by
        rw [Matrix.mul_assoc q1Grid8DetailInclusion q1Grid8Schur q1Grid8Schur⁻¹,
          q1_grid8_schur_inverse.1, Matrix.mul_one]
      _ = 1 := q1_grid8_ritz_partition
  have hi := Matrix.inv_eq_right_inv hright
  exact sub_eq_iff_eq_add.mpr (hi.trans (add_comm _ _))

end QuantumAlgorithmResearch.RitzQuantumAccess

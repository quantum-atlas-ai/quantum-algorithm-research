import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellParity
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! original-object bridge. Three actual endpoint/edge rows give
the extracted paired-cell Schur matrix, for every positive N including N1.
This is an exact mathematical Gram, not yet the native normalized column. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellFactor
open Matrix
open scoped BigOperators
set_option autoImplicit false

noncomputable def rows (s0 s1 : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![(Real.sqrt s0:ℂ), 0; 0, (Real.sqrt s0:ℂ);
    -(Real.sqrt s1:ℂ), (Real.sqrt s1:ℂ)]

theorem local_gram (s0 s1 : ℝ) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) :
    (rows s0 s1)ᴴ * rows s0 s1 =
      (s0:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s1:ℂ) • q1CellLocalEdge := by
  have hs0 : (Real.sqrt s0:ℂ)^2=(s0:ℂ) := by exact_mod_cast Real.sq_sqrt h0
  have hs1 : (Real.sqrt s1:ℂ)^2=(s1:ℂ) := by exact_mod_cast Real.sq_sqrt h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rows,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      q1CellLocalEdge] <;> ring_nf <;> simp [hs0,hs1]

private theorem eval_adjoint {N : ℕ} [NeZero N] (c : Fin N) :
    (q1CellEvaluation c)ᴴ=(q1CellEvaluation c)ᵀ := by
  ext i e
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,q1CellEvaluation]

private theorem endpoint_action {N : ℕ} [NeZero N] (c i : Fin N) (u : Fin N → ℂ) :
    (((q1CellEvaluation c)ᵀ*q1CellEvaluation c)*ᵥu) i =
      (if i=c then u c else 0)+(if i=q1Next c then u (q1Next c) else 0) := by
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,q1CellEvaluation,
    Matrix.transpose_apply,ite_mul]

theorem endpoint_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    (∑ c, a c • ((q1CellEvaluation c)ᵀ*q1CellEvaluation c)) =
      q1CoarseEndpointDiagonal N a := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,endpoint_action]
  simp_rw [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    q1_next_iff_prev]
  simp [q1CoarseEndpointDiagonal,Matrix.mulVec_diagonal,q1_next_prev,add_mul,add_comm]

noncomputable def factor {N : ℕ} [NeZero N] (s0 s1 : ℝ) (c : Fin N) :
    Matrix (Fin 3) (Fin N) ℂ := rows s0 s1 * q1CellEvaluation c

theorem weighted_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ) (s0 s1 : ℝ)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) :
    (∑ c, a c • ((factor s0 s1 c)ᴴ*factor s0 s1 c)) =
      (s0:ℂ) • q1CoarseEndpointDiagonal N a + (s1:ℂ) • q1WeightedCellEdge N a := by
  have hc (c : Fin N) :
      (factor s0 s1 c)ᴴ*factor s0 s1 c =
        (s0:ℂ) • ((q1CellEvaluation c)ᵀ*q1CellEvaluation c) +
        (s1:ℂ) • ((q1CellEvaluation c)ᵀ*q1CellLocalEdge*q1CellEvaluation c) := by
    unfold factor
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rows s0 s1)ᴴ,local_gram s0 s1 h0 h1]
    simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      eval_adjoint]
  simp_rw [hc,smul_add,smul_comm (a _),Finset.sum_add_distrib]
  rw [← Finset.smul_sum,← Finset.smul_sum,endpoint_gram]
  rfl

/-- The original Schur extracted from the actual fine-cell parity matrix is
the weighted Gram of these three physical rows. No supplied Schur promise. -/
theorem original_schur_gram (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) (tau : ℝ) (htau : 0 < tau) :
    q1PairedCellSchur N a (tau:ℂ) =
      ∑ c, a c • ((factor (tau*(1+tau/12)/(1+tau/3))
        ((1-tau/6)^2/(2*(1+tau/3))) c)ᴴ *
        factor (tau*(1+tau/12)/(1+tau/3)) ((1-tau/6)^2/(2*(1+tau/3))) c) := by
  have hd : 0 < 1+tau/3 := by positivity
  have hdc : (1:ℂ)+(tau:ℂ)/3 ≠ 0 := by exact_mod_cast hd.ne'
  rw [q1_paired_cell_schur_formula N a (tau:ℂ) ha hdc,
    weighted_gram N a _ _ (by positivity) (by positivity)]
  push_cast
  rfl

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellFactor

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreenData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolNorms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Green and Ritz identities for the actual signed Q1 alias operator

The nonzero branch constructs an inverse from the actual coarse solve and
Schur lift. The zero coarse branch is kept separate, retaining all three
positive detail modes. No inverse or Ritz identity is assumed as an input.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

private def q1SymbolDetailInclusion : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun i j => if i = q1DetailIndex j then 1 else 0

/-- The actual tensor-sum symbol is Hermitian, for all real parameters. -/
theorem q1_symbol_operator_adjoint (c₁ c₂ : ℝ) :
    (q1SymbolOperator c₁ c₂)ᴴ = q1SymbolOperator c₁ c₂ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [q1SymbolOperator, q1RotatedSymbol, Matrix.conjTranspose_apply]

private theorem q1_symbol_coarse_entry (c₁ c₂ : ℝ) :
    q1SymbolOperator c₁ c₂ (0,0) (0,0) = (q1SymbolCoarseValue c₁ c₂ : ℂ) := by
  simp [q1SymbolOperator, q1RotatedSymbol, q1SymbolCoarseValue]

private theorem q1_symbol_coupling_entry (c₁ c₂ : ℝ) (j : Fin 3) :
    q1SymbolCoupling c₁ c₂ 0 j =
      q1SymbolOperator c₁ c₂ (0,0) (q1DetailIndex j) /
        (q1SymbolCoarseValue c₁ c₂ : ℂ) := by
  fin_cases j <;>
    simp [q1SymbolCoupling, q1SymbolOperator, q1RotatedSymbol, q1SymbolCoarseValue,
      q1DetailIndex, div_eq_mul_inv]

private theorem q1_symbol_schur_entry (c₁ c₂ : ℝ) (i j : Fin 3) :
    q1SymbolSchur c₁ c₂ i j =
      q1SymbolOperator c₁ c₂ (q1DetailIndex i) (q1DetailIndex j) -
        q1SymbolOperator c₁ c₂ (q1DetailIndex i) (0,0) *
          (q1SymbolCoarseValue c₁ c₂ : ℂ)⁻¹ *
          q1SymbolOperator c₁ c₂ (0,0) (q1DetailIndex j) := by
  fin_cases i <;> fin_cases j <;>
    simp [q1SymbolSchur, Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock, q1SymbolOperator, q1RotatedSymbol,
      q1SymbolCoarseValue, q1DetailIndex, div_eq_mul_inv, pow_two] <;> ring

private theorem q1_symbol_lift_entries (c₁ c₂ : ℝ) :
    q1SymbolRitzLift c₁ c₂ = fun i j =>
      if i = (0,0) then
        -q1SymbolOperator c₁ c₂ (0,0) (q1DetailIndex j) /
          (q1SymbolCoarseValue c₁ c₂ : ℂ)
      else q1SymbolDetailInclusion i j := by
  ext i j
  by_cases hi : i = (0,0) <;>
    simp [q1SymbolRitzLift, q1SymbolDetailInclusion, hi,
      q1_symbol_coupling_entry, neg_div]

private theorem q1_symbol_lift_equation (c₁ c₂ : ℝ)
    (hT : q1SymbolCoarseValue c₁ c₂ ≠ 0) :
    q1SymbolOperator c₁ c₂ * q1SymbolRitzLift c₁ c₂ =
      q1SymbolDetailInclusion * q1SymbolSchur c₁ c₂ := by
  have hTc : (q1SymbolCoarseValue c₁ c₂ : ℂ) ≠ 0 := by exact_mod_cast hT
  rw [q1_symbol_lift_entries]
  ext ⟨i,j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, q1SymbolDetailInclusion, q1DetailIndex,
      q1_symbol_schur_entry, q1_symbol_coarse_entry,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    first | (solve | ring) | (field_simp [hTc]; ring)

private theorem q1_symbol_ritz_partition (c₁ c₂ : ℝ)
    (hT : q1SymbolCoarseValue c₁ c₂ ≠ 0) :
    q1SymbolOperator c₁ c₂ * q1SymbolCoarseInverse c₁ c₂ +
      q1SymbolDetailInclusion * (q1SymbolRitzLift c₁ c₂)ᴴ = 1 := by
  have hTc : (q1SymbolCoarseValue c₁ c₂ : ℂ) ≠ 0 := by exact_mod_cast hT
  have hs (i j : Fin 2 × Fin 2) :
      star (q1SymbolOperator c₁ c₂ i j) = q1SymbolOperator c₁ c₂ j i := by
    exact congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => A j i)
      (q1_symbol_operator_adjoint c₁ c₂)
  rw [q1_symbol_lift_entries]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three, q1SymbolDetailInclusion,
      q1SymbolCoarseInverse, q1DetailIndex, q1_symbol_coarse_entry, hs,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    first | (solve | ring) | field_simp [hTc]

private theorem q1_symbol_constructed_right_inverse (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    q1SymbolOperator c₁ c₂ *
      (q1SymbolCoarseInverse c₁ c₂ + q1SymbolRitzCorrection c₁ c₂) = 1 := by
  have hT := (q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne).2.2.1
  change 0 < q1SymbolCoarseValue c₁ c₂ at hT
  have hi := (q1_symbol_schur_inverse_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne).1
  calc
    _ = q1SymbolOperator c₁ c₂ * q1SymbolCoarseInverse c₁ c₂ +
        (q1SymbolOperator c₁ c₂ * q1SymbolRitzLift c₁ c₂) *
          (q1SymbolSchur c₁ c₂)⁻¹ * (q1SymbolRitzLift c₁ c₂)ᴴ := by
      simp only [q1SymbolRitzCorrection, Matrix.mul_add, Matrix.mul_assoc]
    _ = q1SymbolOperator c₁ c₂ * q1SymbolCoarseInverse c₁ c₂ +
        (q1SymbolDetailInclusion * q1SymbolSchur c₁ c₂) *
          (q1SymbolSchur c₁ c₂)⁻¹ * (q1SymbolRitzLift c₁ c₂)ᴴ := by
      rw [q1_symbol_lift_equation c₁ c₂ hT.ne']
    _ = q1SymbolOperator c₁ c₂ * q1SymbolCoarseInverse c₁ c₂ +
        q1SymbolDetailInclusion * (q1SymbolRitzLift c₁ c₂)ᴴ := by
      rw [Matrix.mul_assoc q1SymbolDetailInclusion (q1SymbolSchur c₁ c₂)
        (q1SymbolSchur c₁ c₂)⁻¹, hi, Matrix.mul_one]
    _ = 1 := q1_symbol_ritz_partition c₁ c₂ hT.ne'

/-- A genuine two-sided inverse of the full nonzero coarse alias block,
constructed from its coarse solve and the already proved Schur inverse. -/
theorem q1_symbol_operator_inverse (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    q1SymbolOperator c₁ c₂ * (q1SymbolOperator c₁ c₂)⁻¹ = 1 ∧
      (q1SymbolOperator c₁ c₂)⁻¹ * q1SymbolOperator c₁ c₂ = 1 := by
  have hr := q1_symbol_constructed_right_inverse c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  have hi := Matrix.inv_eq_right_inv hr
  rw [hi]
  exact ⟨hr, mul_eq_one_comm.mpr hr⟩

/-- The actual inverse difference at every signed nonzero coarse alias pair. -/
theorem q1_symbol_ritz_inverse_difference (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    (q1SymbolOperator c₁ c₂)⁻¹ - q1SymbolCoarseInverse c₁ c₂ =
      q1SymbolRitzCorrection c₁ c₂ := by
  have hi := Matrix.inv_eq_right_inv
    (q1_symbol_constructed_right_inverse c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne)
  exact sub_eq_iff_eq_add.mpr (hi.trans (add_comm _ _))

/-- The zero coarse branch consists exactly of the four signed endpoint pairs. -/
theorem q1_symbol_coarse_zero_iff (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    q1SymbolCoarseValue c₁ c₂ = 0 ↔ c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 := by
  constructor
  · intro hT
    constructor
    · by_contra hc
      have hp := (q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
        (Or.inl hc)).2.2.1
      change 0 < q1SymbolCoarseValue c₁ c₂ at hp
      rw [hT] at hp
      exact (lt_irrefl 0) hp
    · by_contra hc
      have hp := (q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
        (Or.inr hc)).2.2.1
      change 0 < q1SymbolCoarseValue c₁ c₂ at hp
      rw [hT] at hp
      exact (lt_irrefl 0) hp
  · rintro ⟨h₁, h₂⟩
    norm_num [q1SymbolCoarseValue, h₁, h₂]

/-- At every zero coarse symbol, all four signed endpoint combinations give
the same operator, zero coupling, and invertible three-dimensional Schur block. -/
theorem q1_symbol_zero_blocks (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hT : q1SymbolCoarseValue c₁ c₂ = 0) :
    q1SymbolOperator c₁ c₂ = Matrix.diagonal
      (fun i : Fin 2 × Fin 2 => if i = (0,0) then 0 else if i = (1,1) then 24 else 12) ∧
      q1SymbolCoupling c₁ c₂ = 0 ∧
      q1SymbolSchur c₁ c₂ = Matrix.diagonal ![(12 : ℂ), 12, 24] := by
  obtain ⟨h₁, h₂⟩ := (q1_symbol_coarse_zero_iff c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁).mp hT
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [q1SymbolOperator, q1RotatedSymbol, h₁, h₂, Matrix.diagonal_apply]
  · ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [q1SymbolCoupling, h₁, h₂,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [q1SymbolSchur, Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock, h₁, h₂, Matrix.diagonal_apply,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The actual correction at a zero coarse symbol is the explicit Green
matrix of the three positive detail modes, not the ordinary inverse of `A`. -/
theorem q1_symbol_zero_correction (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hT : q1SymbolCoarseValue c₁ c₂ = 0) :
    q1SymbolRitzCorrection c₁ c₂ = q1SymbolZeroGreen := by
  have hb := q1_symbol_zero_blocks c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hT
  have hi : (q1SymbolSchur c₁ c₂)⁻¹ =
      Matrix.diagonal ![(1 / 12 : ℂ), 1 / 12, 1 / 24] := by
    apply Matrix.inv_eq_right_inv
    rw [hb.2.2, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  unfold q1SymbolRitzCorrection
  rw [hi]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, q1SymbolRitzLift, hb.2.1, q1SymbolZeroGreen, q1DetailIndex,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The retained detail Green matrix has norm at most `1/12` on the zero branch. -/
theorem q1_symbol_zero_correction_norm (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hT : q1SymbolCoarseValue c₁ c₂ = 0) :
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤ (1 / 12 : ℝ) := by
  rw [q1_symbol_zero_correction c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hT,
    q1SymbolZeroGreen, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)).mpr ?_
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num

private theorem q1_symbol_parameters_nonzero (c₁ c₂ : ℝ)
    (hT : q1SymbolCoarseValue c₁ c₂ ≠ 0) : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1 := by
  by_cases h₁ : c₁ ^ 2 = 1
  · right
    intro h₂
    apply hT
    norm_num [q1SymbolCoarseValue, h₁, h₂]
  · exact Or.inl h₁

/-- The full Green matrix satisfies the two-sided range-inverse and Penrose
identities for every signed pair, including the zero coarse branch. -/
theorem q1_symbol_green_penrose (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ = q1SymbolRangeProjection c₁ c₂ ∧
      q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ = q1SymbolRangeProjection c₁ c₂ ∧
      q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ =
        q1SymbolOperator c₁ c₂ ∧
      q1SymbolGreen c₁ c₂ * q1SymbolOperator c₁ c₂ * q1SymbolGreen c₁ c₂ =
        q1SymbolGreen c₁ c₂ ∧
      (q1SymbolGreen c₁ c₂)ᴴ = q1SymbolGreen c₁ c₂ ∧
      (q1SymbolRangeProjection c₁ c₂)ᴴ = q1SymbolRangeProjection c₁ c₂ := by
  by_cases hT : q1SymbolCoarseValue c₁ c₂ = 0
  · have hA := (q1_symbol_zero_blocks c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hT).1
    simp only [q1SymbolGreen, q1SymbolRangeProjection, if_pos hT, q1SymbolZeroGreen]
    rw [hA]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
    repeat' constructor
    all_goals
      ext ⟨i,j⟩ ⟨k,l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [Matrix.diagonal_apply]
  · have hi := q1_symbol_operator_inverse c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
      (q1_symbol_parameters_nonzero c₁ c₂ hT)
    simp only [q1SymbolGreen, q1SymbolRangeProjection, if_neg hT]
    refine ⟨hi.1, hi.2, ?_, ?_, ?_, ?_⟩
    · rw [hi.1, Matrix.one_mul]
    · rw [hi.2, Matrix.one_mul]
    · rw [Matrix.conjTranspose_nonsing_inv, q1_symbol_operator_adjoint]
    · simp

/-- The same actual Ritz correction is the Green-minus-coarse-inverse
difference for all signed pairs, with no nonzero-mode assumption. -/
theorem q1_symbol_green_ritz_difference (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    q1SymbolGreen c₁ c₂ - q1SymbolCoarseInverse c₁ c₂ =
      q1SymbolRitzCorrection c₁ c₂ := by
  by_cases hT : q1SymbolCoarseValue c₁ c₂ = 0
  · have hDc : q1SymbolCoarseInverse c₁ c₂ = 0 := by
      simp [q1SymbolCoarseInverse, hT]
    rw [q1SymbolGreen, if_pos hT, hDc, sub_zero]
    exact (q1_symbol_zero_correction c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hT).symm
  · rw [q1SymbolGreen, if_neg hT]
    exact q1_symbol_ritz_inverse_difference c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
      (q1_symbol_parameters_nonzero c₁ c₂ hT)

/-- Uniform dimensionless correction bound on the entire signed parameter
square, including all four zero coarse endpoint combinations. -/
theorem q1_symbol_ritz_correction_norm_all (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    ‖q1SymbolRitzCorrection c₁ c₂‖ ≤ (4 / 3 : ℝ) := by
  by_cases hT : q1SymbolCoarseValue c₁ c₂ = 0
  · exact (q1_symbol_zero_correction_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hT).trans (by norm_num)
  · exact q1_symbol_ritz_correction_norm c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁
      (q1_symbol_parameters_nonzero c₁ c₂ hT)

/-- The uniform bound applies to the actual Green inverse difference itself. -/
theorem q1_symbol_green_difference_norm (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1) :
    ‖q1SymbolGreen c₁ c₂ - q1SymbolCoarseInverse c₁ c₂‖ ≤ (4 / 3 : ℝ) := by
  rw [q1_symbol_green_ritz_difference c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁]
  exact q1_symbol_ritz_correction_norm_all c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁

end QuantumAlgorithmResearch.RitzQuantumAccess

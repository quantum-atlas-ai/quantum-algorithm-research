module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticJointNorm
public import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticNorm
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # A physical sharp xy attainer and the remaining variable-template gap -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The sharp tuple belongs to the full original specified-block domain. -/
theorem quadratic_sharp_block_contraction :
    ‖packingJointBlock quadraticF quadraticSharpTuple‖ ≤ 1 := by
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
    packingJointBlock, quadraticF, quadraticSharpTuple, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two, norm_mul]
  nlinarith [sq_nonneg ‖v (Sum.inl 0,0)‖, sq_nonneg ‖v (Sum.inl 0,1)‖,
    sq_nonneg ‖v (Sum.inl 1,0)‖, sq_nonneg ‖v (Sum.inl 1,1)‖,
    sq_nonneg ‖v (Sum.inl 2,0)‖, sq_nonneg ‖v (Sum.inl 2,1)‖]

/-- The bound is attained, not merely approached in an increasing dimension. -/
theorem quadratic_sharp_xy_norm :
    ‖quadraticSharpTuple false * quadraticSharpTuple true‖ = 1/2 := by
  have he : quadraticSharpTuple false * quadraticSharpTuple true =
      Matrix.diagonal ![(1/2 : ℂ),0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quadraticSharpTuple, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).2
    intro i
    fin_cases i <;> norm_num
  · have h := norm_le_pi_norm (![1/2,0] : Fin 2 → ℂ) 0
    norm_num at h
    exact h

/-- G42: sharp norm 1/2 on the entire joint domain, with a compatible original raw oracle. -/
theorem quadratic_xy_joint_norm :
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 → ‖A false * A true‖ ≤ 1/2) ∧
    ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
      (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
        Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          packingJointBlock quadraticF quadraticSharpTuple ∧
      ‖quadraticSharpTuple false * quadraticSharpTuple true‖ = 1/2 := by
  refine ⟨fun S _ _ A hA => quadratic_xy_norm_bound A hA, ?_⟩
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,hs,quadratic_sharp_xy_norm⟩

/-- G43: removing the fixed constant loss did not remove the pure-xy template loss. -/
theorem adaptive_quadratic_xy_scale_floor (t u v β : ℚ) (hβ : 0 < β)
    (hc : adaptiveQuadraticCheck t 0 u v = true) (he : t^2*v = 1/β) : 1 ≤ β := by
  have hq : 0 ≤ t ∧ |u| ≤ 1 ∧ |v| ≤ 1 ∧ t^2 + |(0 : ℚ)| ≤ 1 := of_decide_eq_true hc
  have hv : v ≤ 1 := (abs_le.mp hq.2.2.1).2
  have ht : t^2 ≤ 1 := by simpa using hq.2.2.2
  have hp : t^2*v ≤ 1 := (mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans (by simpa using ht)
  rw [he] at hp
  simpa using (div_le_iff₀ hβ).mp hp

end QuantumAlgorithmResearch.MultivarNorm

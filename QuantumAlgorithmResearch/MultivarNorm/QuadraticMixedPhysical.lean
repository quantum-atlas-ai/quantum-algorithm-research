module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedWitnessData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticRaw
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Physical mixed-word witnesses in the original specified-block domain -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem mixed_row_bound (a b : ℂ) :
    ‖(4/5 : ℂ)*a + (3/5 : ℂ)*b‖^2 ≤ ‖a‖^2 + ‖b‖^2 := by
  have ht := norm_add_le ((4/5 : ℂ)*a) ((3/5 : ℂ)*b)
  norm_num [norm_mul] at ht
  have hs : ‖(4/5 : ℂ)*a + (3/5 : ℂ)*b‖^2 ≤ ((4/5)*‖a‖ + (3/5)*‖b‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  nlinarith [sq_nonneg (3*‖a‖ - 4*‖b‖)]

/-- Both signs satisfy the complete specified block, including the external identity. -/
theorem quadratic_mixed_block_contraction (neg : Bool) :
    ‖packingJointBlock quadraticF (quadraticMixedTuple neg)‖ ≤ 1 := by
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hrow := mixed_row_bound (v (Sum.inl 1,1)) (v (Sum.inl 2,0))
  cases neg <;>
    norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
      packingJointBlock, quadraticF, quadraticMixedTuple, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two, norm_mul] <;>
    nlinarith [sq_nonneg ‖v (Sum.inl 0,0)‖, sq_nonneg ‖v (Sum.inl 0,1)‖,
      sq_nonneg ‖v (Sum.inl 1,0)‖, sq_nonneg ‖v (Sum.inl 2,1)‖]

/-- G132: the witnesses have actual raw completions on the original auxiliary space. -/
theorem quadratic_mixed_physical : ∀ neg : Bool,
    ‖packingJointBlock quadraticF (quadraticMixedTuple neg)‖ ≤ 1 ∧
    ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
      (quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
        quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          packingJointBlock quadraticF (quadraticMixedTuple neg) := by
  intro neg
  exact ⟨quadratic_mixed_block_contraction neg,
    quadratic_raw_of_contraction (quadraticMixedTuple neg)
      (quadratic_mixed_block_contraction neg)⟩

end QuantumAlgorithmResearch.MultivarNorm

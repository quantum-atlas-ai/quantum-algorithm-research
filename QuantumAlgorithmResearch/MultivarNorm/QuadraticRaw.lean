module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData
public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignal
public import Qatlib.Concepts.QueryComplexity.NormObstruction.Lemma33FactorizationToAlgorithmQuan
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # A compatible raw oracle for the noncommuting quadratic tuple

The existence proof concerns the original access predicate, not the desired
polynomial output. It makes the concrete consumer nonvacuous.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- The full specified block, including its sole external identity, is contractive. -/
theorem quadratic_raw_block_contraction :
    ‖packingJointBlock quadraticF quadraticTuple‖ ≤ 1 := by
  apply Qatlib.Concepts.ReferenceError.RefTraceError.l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  norm_num [Qatlib.Foundations.PureStateMath.BornBridge.norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
    packingJointBlock, quadraticF, quadraticTuple, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two, norm_mul]
  nlinarith [sq_nonneg ‖v (Sum.inl 0,0)‖, sq_nonneg ‖v (Sum.inl 0,1)‖,
    sq_nonneg ‖v (Sum.inl 1,0)‖, sq_nonneg ‖v (Sum.inl 1,1)‖,
    sq_nonneg ‖v (Sum.inl 2,0)‖, sq_nonneg ‖v (Sum.inl 2,1)‖]

/-- The two source matrices do not commute; their ordered products select different states. -/
theorem quadratic_tuple_noncommuting :
    quadraticTuple false * quadraticTuple true ≠ quadraticTuple true * quadraticTuple false := by
  intro h
  have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [quadraticTuple, Matrix.mul_apply, Fin.sum_univ_succ] at hc

/-- Every contractive specified block has a completion on the same original layout. -/
theorem quadratic_raw_of_contraction {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ∃ U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ ∧
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
        (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A := by
  let M := packingJointBlock quadraticF A
  let C := oneQueryClean (1 : Matrix (QuadraticPort × S) (QuadraticPort × S) ℂ)
  obtain ⟨W,K,hW,hact⟩ :=
    Qatlib.Concepts.QueryComplexity.NormObstruction.contraction_unitary_dilation M hM
  have hWC : W * C = Matrix.fromRows M K := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [← Matrix.mulVec_mulVec, C, oneQueryClean, Matrix.fromRows_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec] using hact x
  have hc : Cᴴ * W * C = M := by
    rw [Matrix.mul_assoc, hWC]
    simp [C, oneQueryClean, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]
  let e := (Equiv.sumProdDistrib QuadraticPort QuadraticPort S).symm
  refine ⟨Qatlib.Foundations.PureStateMath.BornBridge.relabelGate e W,
    Qatlib.Concepts.BlockEncoding.EncodingCore.relabelGate_mem_unitary hW e, ?_⟩
  calc
    _ = Cᴴ * W * C := by
      ext ⟨i,s⟩ ⟨j,t⟩
      simp [C, e, quadraticFrame, oneQueryClean, Qatlib.Foundations.PureStateMath.BornBridge.relabelGate,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Matrix.one_apply, apply_ite, ite_mul, eq_comm]
    _ = M := hc

/-- The earlier concrete raw existence result is a consumer of the general completion bridge. -/
theorem quadratic_raw_exists :
    ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
      (quadraticFrame ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
        (quadraticFrame ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        packingJointBlock quadraticF quadraticTuple :=
  quadratic_raw_of_contraction quadraticTuple quadratic_raw_block_contraction

end QuantumAlgorithmResearch.MultivarNorm

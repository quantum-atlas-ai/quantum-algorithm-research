import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualEncoding
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Rectangular clean embeddings with a coherent reference

This is an algebraic bridge, not a state-loader assumption. It allows the
actual ideal/source identity on all raw matrices to be consumed blockwise.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
set_option autoImplicit false
open scoped BigOperators Kronecker

/-- Reference extension of a rectangular conjugation is its Kronecker conjugation. -/
theorem withReference_conjugation {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (M : Matrix J I ℂ) (r : ℕ)
    (X : Matrix (I × Fin r) (I × Fin r) ℂ) :
    withReference (fun A => M * A * M.conjTranspose) r X =
      (M ⊗ₖ (1 : Operator r)) * X * (M ⊗ₖ (1 : Operator r)).conjTranspose := by
  classical
  ext ⟨x,s⟩ ⟨y,t⟩
  simp [withReference, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  simp_rw [apply_ite]
  simp [Finset.sum_ite_irrel]

/-- The concrete reference encoder is the actual clean matrix embedding on each block. -/
theorem embedReference_eq_withReference_embed (r : ℕ)
    (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    embedReference r X = withReference embed r X :=
  (withReference_conjugation embedding r X).symm

/-- Reference extension commutes with composition; spectator coherences are untouched. -/
theorem withReference_comp {I J K : Type*}
    (S : Matrix I I ℂ → Matrix J J ℂ) (T : Matrix J J ℂ → Matrix K K ℂ)
    (r : ℕ) (X : Matrix (I × Fin r) (I × Fin r) ℂ) :
    withReference T r (withReference S r X) = withReference (T ∘ S) r X := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

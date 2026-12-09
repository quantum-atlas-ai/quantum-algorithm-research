import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSourceCore
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Clean physical encoding of the SAME contextual source

The embedding is computed from the concrete wire layout. Isometry is proved,
not supplied as an input field or interpreted as a target-state loader.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open scoped BigOperators Kronecker

/-- The physical layout keeps configuration, logical label and environment distinct. -/
theorem encode_injective : Function.Injective
    (fun x : Logical × Fin 4 => encode x.1.1 x.1.2 x.2) := by
  decide +kernel

/-- In particular, every clean logical input has a distinct physical address. -/
theorem clean_address_injective : Function.Injective
    (fun x : Logical => bitVecEquiv 11 (encode x.1 x.2 0)) := by
  intro x y h
  have he : encode x.1 x.2 0 = encode y.1 y.2 0 := (bitVecEquiv 11).injective h
  have hp := encode_injective (show (fun z : Logical × Fin 4 => encode z.1.1 z.1.2 z.2)
    (x,0) = (fun z : Logical × Fin 4 => encode z.1.1 z.1.2 z.2) (y,0) from he)
  exact congrArg Prod.fst hp

/-- The concrete ten-column clean embedding is an isometry. -/
theorem embedding_isometry : embedding.conjTranspose * embedding = 1 := by
  classical
  ext x y
  have he : encode x.1 x.2 0 = encode y.1 y.2 0 ↔ x = y :=
    ⟨fun h => congrArg Prod.fst (@encode_injective (x, 0) (y, 0) h),
      fun h => by rw [h]⟩
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, embedding,
    he, Matrix.one_apply, eq_comm]

/-- The matrix embedding sends each logical basis column to its actual clean address. -/
theorem embedding_basis (x : Logical) :
    embedding.mulVec (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (bitVecEquiv 11 (encode x.1 x.2 0)) := by
  funext p
  simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, embedding]

/-- Clean encoding does not discard raw trace-norm mass. -/
theorem embed_traceNorm (A : Matrix Logical Logical ℂ) :
    Matrix.traceNorm (embed A) = Matrix.traceNorm A := by
  classical
  rw [embed]
  rw [Matrix.traceNorm_isometry_right (u := embedding) (by
    unfold Matrix.Isometry
    convert embedding_isometry using 1; ext i j; simp [Matrix.one_apply])]
  exact Matrix.traceNorm_isometry_left (u := embedding) (by
    unfold Matrix.Isometry
    convert embedding_isometry using 1; ext i j; simp [Matrix.one_apply])

/-- The concrete reference embedding is an isometry even at reference dimension zero. -/
theorem embedding_reference_isometry (r : ℕ) :
    (embedding ⊗ₖ (1 : Operator r)).conjTranspose *
      (embedding ⊗ₖ (1 : Operator r)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, embedding_isometry, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- Arbitrary complex input/reference trace norm is preserved by the actual clean embedding. -/
theorem embedReference_traceNorm (r : ℕ)
    (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    Matrix.traceNorm (embedReference r X) = Matrix.traceNorm X := by
  classical
  rw [embedReference]
  rw [Matrix.traceNorm_isometry_right (u := embedding ⊗ₖ (1 : Operator r)) (by
    unfold Matrix.Isometry
    convert embedding_reference_isometry r using 1; ext i j; simp [Matrix.one_apply])]
  exact Matrix.traceNorm_isometry_left (u := embedding ⊗ₖ (1 : Operator r)) (by
    unfold Matrix.Isometry
    convert embedding_reference_isometry r using 1; ext i j; simp [Matrix.one_apply])

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedSignedIdeal
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedCompiler
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual sign suffix transports all physical/reference errors

The approximate unsigned output may have dirty failure components. Global
unitarity of the actual sign word transports their norm without treating
that word as a diagonal predicate on those components.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

def sharedUnsignedWord (s r q : ℕ) (v : List ℚ) : List FiniteGateCode :=
  sharedLower ((rowPrefixSchedule (directionMass v) r).flatMap (fun (bit,pref,p) =>
    sharedTreeNode p (sharedTarget s r q bit) (sharedLabel s r q) (sharedLocal s r q)
      (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)
      ((sharedSystem s r q).drop (bit+1)) pref))

theorem sharedPreparationWord_split (s r q : ℕ) (v : List ℚ) :
    sharedPreparationWord s r q v = sharedUnsignedWord s r q v ++ sharedLower
      (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q)) := by
  simp only [sharedPreparationWord, sharedPreparationNative, sharedSystem_length,
    sharedLower_append, sharedUnsignedWord, sharedTarget]

/-- Uniform bound for arbitrary rectangular input and any finite reference,
including empty types. This does not yet bound the unsigned tree error. -/
theorem sharedSigns_reference_transport {J R : Type*} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (s r q : ℕ) (v : List ℚ)
    (D : Matrix (Reg (sharedWidth s r q)) J ℂ) :
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * D -
        sharedSignedIdeal v s r q * D) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
        sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)) * D) ⊗ₖ
          (1 : Matrix R R ℂ)‖ := by
  let S := finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
    (sharedSignsNative v (sharedSystem s r q) (sharedPrefix s r q) (sharedWork s r q)))
  have hw : (sharedSystem s r q).length-2 ≤ (sharedWork s r q).length := by
    simp only [sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  have hS : S ∈ Matrix.unitaryGroup _ ℂ := (finite_code_word_determinant_invariant _ _
    (sharedSigns_legal v _ _ _ (shared_test_nodup s r q) hw)).1
  have hu : Sᴴ*S = 1 := Unitary.star_mul_self_of_mem hS
  have hg : (S ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (S ⊗ₖ 1) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hu, Matrix.one_mul]
    simp
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (S ⊗ₖ (1 : Matrix R R ℂ))
  rw [hg] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix (Reg (sharedWidth s r q) × R)
    (Reg (sharedWidth s r q) × R) ℂ) (IsStarProjection.one _)
  have hs : ‖S ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (S ⊗ₖ (1 : Matrix R R ℂ))]
  let E := (finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
    sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)) * D
  have he : finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * D -
      sharedSignedIdeal v s r q * D = S * E := by
    rw [sharedPreparationWord_split, finiteWordMatrix_append, sharedSignedIdeal]
    simp only [E, S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [he]
  have hk : (S*E) ⊗ₖ (1 : Matrix R R ℂ) =
      (S ⊗ₖ (1 : Matrix R R ℂ)) * (E ⊗ₖ 1) := by
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul S E
      (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  rw [hk]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hs)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedHalfError
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Full physical/reference error of each actual shared tree node -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

private theorem extra_reference_norm {R : Type*} [Fintype R] [DecidableEq R]
    {N : ℕ} (flag extra : Fin N) (ws : List (Fin N)) :
    ‖workExtraProjector flag ws extra ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by
  have hp : IsStarProjection (workExtraProjector flag ws extra) := by
    rw [isStarProjection_iff']
    constructor
    · change workExtraProjector flag ws extra * workExtraProjector flag ws extra = _
      rw [workExtraProjector, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      split <;> simp
    · change (workExtraProjector flag ws extra)ᴴ = _
      ext x y
      by_cases hxy : x = y
      · subst y
        by_cases h : x.val extra = false <;> simp [workExtraProjector, Matrix.conjTranspose_apply, h]
      · simp [workExtraProjector, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
  apply IsStarProjection.norm_le
  rw [isStarProjection_iff']
  constructor
  · change (_ ⊗ₖ (1 : Matrix R R ℂ)) * (_ ⊗ₖ 1) = _
    rw [← Matrix.mul_kronecker_mul, hp.isIdempotentElem.eq, Matrix.one_mul]
  · change (_ ⊗ₖ (1 : Matrix R R ℂ))ᴴ = _
    have hs : (workExtraProjector flag ws extra)ᴴ = workExtraProjector flag ws extra := hp.isSelfAdjoint.star_eq
    rw [Matrix.conjTranspose_kronecker, hs, Matrix.conjTranspose_one]

/-- Direct, controlled and exact-half branches are the actual emitted words.
Only the input is restricted; every dirty/failure output row remains. -/
theorem sharedTreeNode_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q bit pref : ℕ) (hb : bit < r) (hq : 2 ≤ q) (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖(workColumns (sharedLocal s r q) (sharedWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedLower
        (sharedTreeNode p (sharedTarget s r q bit) (sharedLabel s r q) (sharedLocal s r q)
          (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)
          ((sharedSystem s r q).drop (bit+1)) pref)) -
        sharedNodeIdeal s r q bit pref (realRotation (Real.sqrt (1-(p : ℝ))) (Real.sqrt (p : ℝ)))) *
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 12 / ((2^q : ℕ) : ℝ) := by
  have hd := shared_body_nodup s r q bit hb
  have hw : q-1 ≤ (sharedWork s r q).length := by
    rw [sharedWork_length]
    have h := Nat.le_max_left q r
    omega
  have ht : ((sharedSystem s r q).drop (bit+1)).length-1 ≤ (sharedWork s r q).length := by
    simp only [List.length_drop, sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  by_cases hh : p = 1/2
  · subst p
    have he := sharedHalf_node_error_zero (sharedLabel s r q) (sharedLocal s r q)
      (sharedPrefix s r q) (sharedExtra s r q) (sharedTarget s r q bit)
      (sharedWork s r q) ((sharedSystem s r q).drop (bit+1)) pref hd
      (shared_high_test_nodup s r q bit) ht
    simp only [sharedNodeIdeal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at he ⊢
    norm_num only [show (1 : ℝ)-(1/2 : ℝ) = 1/2 by norm_num] at ⊢
    rw [he]
    simp only [Matrix.zero_kronecker, norm_zero]
    positivity
  · rw [sharedTreeNode_nonhalf p hh]
    unfold sharedNodeIdeal
    split
    · rw [sharedPositiveRotation_eq]
      let E := workColumns (sharedLocal s r q) (sharedWork s r q)
        (finiteCodeWordMatrix (sharedWidth s r q)
          (rationalRotationCode p false false (sharedLabel s r q) (sharedLocal s r q)
            (sharedTarget s r q bit) (sharedWork s r q)) -
          wireGate _ (sharedTarget s r q bit) (realRotation (signedRoot false (1-p)) (signedRoot false p))) *
          workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q)
      change ‖(E * workExtraProjector _ _ _) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _
      have hk : (E * workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) ⊗ₖ
          (1 : Matrix R R ℂ) = (E ⊗ₖ (1 : Matrix R R ℂ)) * (workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q) ⊗ₖ 1) := by
        simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul E
          (workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q))
          (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
      rw [hk]
      refine (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (extra_reference_norm _ _ _)).trans ?_)
      exact rationalRotation_physical_reference_error p hp hp1 hq false false _ (sharedLabel_injective s r q)
        _ _ _ hd.of_cons.of_cons hw
    · rw [sharedPositiveRotation_eq]
      exact patternControlled_physical_reference_error p hp hp1 hq false false _ (sharedLabel_injective s r q)
        _ _ _ _ _ _ _ hd (shared_high_test_nodup s r q bit) hw ht

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

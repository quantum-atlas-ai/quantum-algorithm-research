import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedNodeError
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTransport
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual unsigned shared tree's full-output product hybrid

The explicit ideal factors preserve the common input frame. Actual
intermediate states and their dirty failure components are unrestricted.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

def sharedNodeWord (s r q : ℕ) (a : ℕ × ℕ × ℚ) : List FiniteGateCode :=
  sharedLower (sharedTreeNode a.2.2 (sharedTarget s r q a.1) (sharedLabel s r q) (sharedLocal s r q)
    (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)
    ((sharedSystem s r q).drop (a.1+1)) a.2.1)

def sharedUnsignedScheduleWord (s r q : ℕ) (rs : List (ℕ × ℕ × ℚ)) : List FiniteGateCode :=
  rs.flatMap (sharedNodeWord s r q)

theorem sharedUnsignedScheduleWord_cons (s r q : ℕ) (a : ℕ × ℕ × ℚ) (rs : List (ℕ × ℕ × ℚ)) :
    sharedUnsignedScheduleWord s r q (a::rs) =
      sharedNodeWord s r q a ++ sharedUnsignedScheduleWord s r q rs := rfl

theorem sharedUnsignedScheduleWord_legal (s r q : ℕ) (rs : List (ℕ × ℕ × ℚ))
    (hb : ∀ a ∈ rs, a.1 < r) : finiteWordLegal (sharedWidth s r q) (sharedUnsignedScheduleWord s r q rs) = true := by
  have hw : q-1 ≤ (sharedWork s r q).length := by
    rw [sharedWork_length]; have h := Nat.le_max_left q r; omega
  have ht (bit : ℕ) : ((sharedSystem s r q).drop (bit+1)).length-2 ≤ (sharedWork s r q).length := by
    simp only [List.length_drop, sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have ha := sharedTreeNode_legal a.2.2 (sharedTarget s r q a.1) (sharedLabel s r q)
      (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)
      ((sharedSystem s r q).drop (a.1+1)) a.2.1 (shared_body_nodup s r q a.1 (hb a (by simp)))
      (shared_high_test_nodup s r q a.1) hw (ht a.1)
    have ht' := ih (fun b hm => hb b (by simp [hm]))
    simpa only [sharedUnsignedScheduleWord_cons, sharedNodeWord, finiteWordLegal, List.all_append,
      Bool.and_eq_true] using And.intro ha ht'

theorem sharedUnsignedSchedule_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (rs : List (ℕ × ℕ × ℚ))
    (hv : ∀ a ∈ rs, a.1 < r ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1) :
    ‖(workColumns (sharedLocal s r q) (sharedWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedScheduleWord s r q rs) -
        sharedScheduleIdeal s r q rs) *
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ (rs.length : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  induction rs with
  | nil => simp [sharedUnsignedScheduleWord, sharedScheduleIdeal, finiteCodeWordMatrix, workColumns]
  | cons a rs ih =>
    have ha := hv a (by simp)
    have ht : ∀ b ∈ rs, b.1 < r ∧ 0 ≤ b.2.2 ∧ b.2.2 ≤ 1 := fun b hb => hv b (by simp [hb])
    have hrot := realRotation_unitary _ _ (rational_target_unit_circle a.2.2 ha.2.1 ha.2.2 false false)
    rw [← sharedPositiveRotation_eq] at hrot
    have hi := sharedNodeIdeal_invariants s r q a.1 a.2.1 ha.1 _ hrot
    have hQ : workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q a.1 a.2.1
        (realRotation (Real.sqrt (1-(a.2.2 : ℝ))) (Real.sqrt (a.2.2 : ℝ)))) *
        (workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
          workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) =
        (workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
          workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) *
          workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q a.1 a.2.1
            (realRotation (Real.sqrt (1-(a.2.2 : ℝ))) (Real.sqrt (a.2.2 : ℝ)))) := by
      rw [← Matrix.mul_assoc, hi.2.2.1, Matrix.mul_assoc, hi.2.2.2, ← Matrix.mul_assoc]
    have hV := (finite_code_word_determinant_invariant _ _
      (sharedUnsignedScheduleWord_legal s r q rs (fun b hb => (ht b hb).1))).1
    have hs := physical_hybrid_step_reference (R := R) (sharedLocal s r q) (sharedWork s r q)
      (workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
        workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q))
      (finiteCodeWordMatrix _ (sharedNodeWord s r q a))
      (sharedNodeIdeal s r q a.1 a.2.1 (realRotation (Real.sqrt (1-(a.2.2 : ℝ))) (Real.sqrt (a.2.2 : ℝ))))
      (finiteCodeWordMatrix _ (sharedUnsignedScheduleWord s r q rs)) (sharedScheduleIdeal s r q rs)
      hi.2.1 hQ hV (workMatrix_unitary _ _ _ hi.1 hi.2.1)
    have he := sharedTreeNode_physical_reference_error (R := R) s r q a.1 a.2.1 ha.1 hq a.2.2 ha.2.1 ha.2.2
    have hc := hs.trans (by simpa only [sharedNodeWord, Matrix.mul_assoc] using add_le_add he (ih ht))
    rcases a with ⟨bit,pref,p⟩
    simp only [sharedUnsignedScheduleWord_cons, finiteWordMatrix_append, sharedScheduleIdeal] at hc ⊢
    simpa only [Matrix.mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm] using hc

theorem sharedUnsignedWord_schedule (s r q : ℕ) (v : List ℚ) :
    sharedUnsignedWord s r q v = sharedUnsignedScheduleWord s r q (rowPrefixSchedule (directionMass v) r) := by
  unfold sharedUnsignedWord sharedUnsignedScheduleWord sharedLower
  induction rowPrefixSchedule (directionMass v) r with
  | nil => rfl
  | cons a rs ih =>
    rcases a with ⟨bit,pref,p⟩
    simpa only [List.flatMap_cons, List.flatMap_append, sharedNodeWord, sharedLower] using
      congrArg (_ ++ ·) ih

/-- The direction itself supplies every validity premise and the slot bound. -/
theorem sharedUnsignedWord_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) :
    ‖(workColumns (sharedLocal s r q) (sharedWork s r q)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
        sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)) *
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  rw [sharedUnsignedWord_schedule]
  refine (sharedUnsignedSchedule_error s r q hq _ (by
    intro a ha
    exact ⟨rowPrefixSchedule_bit_lt _ _ _ _ _ ha, (direction_request v r a.1 a.2.1 a.2.2 ha).2⟩)).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast rowPrefixSchedule_length_le (directionMass v) r
  · positivity

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

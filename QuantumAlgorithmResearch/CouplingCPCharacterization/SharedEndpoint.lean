import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedInput
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual signed direction preparation with full physical/reference error

Both the target and the input embeddings are computed from the actual
registers and direction. The same paid word supplies the quantum resources.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

noncomputable def sharedDirectionMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (Reg (sharedWidth s r q)) (Fin (2^s)) ℂ :=
  fun y a => (∑ j ∈ Finset.range (2^r),
    (((v[j]?.getD 0 : ℚ) : ℝ) / Real.sqrt (directionNormSq v : ℝ) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q a.val j)) y

theorem sharedSignedIdeal_mul_input (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    sharedSignedIdeal v s r q * sharedInput s r q = sharedDirectionMatrix s r q v := by
  ext y a
  exact congrFun (sharedSignedIdeal_prepares v s r q a.val hs hv) y

theorem sharedSignedIdeal_unitary (s r q : ℕ) (v : List ℚ) :
    sharedSignedIdeal v s r q ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  have aux (rs : List (ℕ × ℕ × ℚ)) (hv : ∀ a ∈ rs, a.1 < r ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1) :
      sharedScheduleIdeal s r q rs ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
    induction rs with
    | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
    | cons a rs ih =>
      have ha := hv a (by simp)
      have hrot := realRotation_unitary _ _ (rational_target_unit_circle a.2.2 ha.2.1 ha.2.2 false false)
      rw [← sharedPositiveRotation_eq] at hrot
      have hi := (sharedNodeIdeal_invariants s r q a.1 a.2.1 ha.1 _ hrot).1
      have ht := ih (fun b hb => hv b (by simp [hb]))
      rcases a with ⟨bit,pref,p⟩
      exact (Matrix.unitaryGroup _ ℂ).mul_mem ht hi
  have hw : (sharedSystem s r q).length-2 ≤ (sharedWork s r q).length := by
    simp only [sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  exact (Matrix.unitaryGroup _ ℂ).mul_mem
    (finite_code_word_determinant_invariant _ _
      (sharedSigns_legal v _ _ _ (shared_test_nodup s r q) hw)).1
    (aux _ (by
      intro a ha
      exact ⟨rowPrefixSchedule_bit_lt _ _ _ _ _ ha, (direction_request v r a.1 a.2.1 a.2.2 ha).2⟩))

theorem sharedUnsigned_input_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
      sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)) * sharedInput s r q) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  let D := finiteCodeWordMatrix (sharedWidth s r q) (sharedUnsignedWord s r q v) -
    sharedScheduleIdeal s r q (rowPrefixSchedule (directionMass v) r)
  let H := workColumns (sharedLocal s r q) (sharedWork s r q) D *
    workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
    workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q)
  have hf : H * sharedFrameInput s r q = D * sharedInput s r q := shared_error_input_factor s r q D
  have hk : (D * sharedInput s r q) ⊗ₖ (1 : Matrix R R ℂ) =
      (H ⊗ₖ (1 : Matrix R R ℂ)) * (sharedFrameInput s r q ⊗ₖ 1) := by
    simpa only [Matrix.one_mul, hf] using
      Matrix.mul_kronecker_mul H (sharedFrameInput s r q) (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  change ‖(D * sharedInput s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _
  rw [hk]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (sharedFrameInput_reference_norm s r q)).trans
      (sharedUnsignedWord_error s r q hq v))

/-- The actual whole signed program, full output and arbitrary finite
reference. No actual cleanup, state-loader or output certificate is assumed. -/
theorem sharedPreparation_direction_error {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q -
        sharedDirectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  have ht := sharedSigns_reference_transport (R := R) s r q v (sharedInput s r q)
  rw [sharedSignedIdeal_mul_input s r q v hs hv] at ht
  exact ht.trans (sharedUnsigned_input_error s r q hq v)

theorem sharedPreparation_input_isometry (s r q : ℕ) (v : List ℚ) :
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q)ᴴ *
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q) = 1 := by
  have hu : (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v))ᴴ *
      finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) = 1 :=
    Unitary.star_mul_self_of_mem (sharedPreparation_resources s r q v).2.1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (sharedInput s r q)ᴴ *
        ((finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v))ᴴ *
          finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v)) * sharedInput s r q := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu]; simpa using sharedInput_isometry s r q

theorem sharedDirectionMatrix_isometry (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    (sharedDirectionMatrix s r q v)ᴴ * sharedDirectionMatrix s r q v = 1 := by
  have hu : (sharedSignedIdeal v s r q)ᴴ * sharedSignedIdeal v s r q = 1 :=
    Unitary.star_mul_self_of_mem (sharedSignedIdeal_unitary s r q v)
  rw [← sharedSignedIdeal_mul_input s r q v hs hv, Matrix.conjTranspose_mul]
  calc
    _ = (sharedInput s r q)ᴴ * ((sharedSignedIdeal v s r q)ᴴ * sharedSignedIdeal v s r q) *
        sharedInput s r q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu]; simpa using sharedInput_isometry s r q

/-- The computed actual word supplies the signed preparation guarantee,
isometries, exact quantum bill and width bound in one consumer. -/
theorem sharedPreparation_direction_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 2 ≤ q) (v : List ℚ) (hs : v.length ≤ 2^r) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteWordLegal (sharedWidth s r q) (sharedPreparationWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) =
      sharedPreparationBill s r q v ∧
    sharedPreparationBill s r q v ≤ (2^r-1) *
      (2*(32*r+1)+17*(36*q*(32*q+1)+134*q+186)) + v.length * (2*(32*r+1)+4) ∧
    sharedWidth s r q ≤ s+4*r+4*q+7 ∧
    (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q)ᴴ *
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q) = 1 ∧
    (sharedDirectionMatrix s r q v)ᴴ * sharedDirectionMatrix s r q v = 1 ∧
    ‖(finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) * sharedInput s r q -
        sharedDirectionMatrix s r q v) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ((2^r-1 : ℕ) : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  have hr := sharedPreparation_resources s r q v
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2,
    sharedPreparation_input_isometry s r q v, sharedDirectionMatrix_isometry s r q v hs hv,
    sharedPreparation_direction_error s r q hq v hs hv⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

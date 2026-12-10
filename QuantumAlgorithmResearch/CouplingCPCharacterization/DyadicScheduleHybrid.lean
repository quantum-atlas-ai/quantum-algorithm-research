import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicRequest
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual ordered paid request word and its all-output hybrid

The ideal product is explicit, not a supplied correct-output certificate.
Its later identification with reverse-row amplitudes is a separate theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical Matrix.Norms.L2Operator Kronecker

def rowScheduleCode {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N)) : List FiniteGateCode :=
  rs.flatMap (rowRequestCode label c extra flag ws)

def rowScheduleCost {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N)) : ℕ :=
  (rs.map (rowRequestCost label flag ws)).sum

noncomputable def rowScheduleIdeal {N : ℕ} (c : Fin N) (ws : List (Fin N)) :
    List (RowRotationRequest N) → Matrix (Reg N) (Reg N) ℂ
  | [] => 1
  | r :: rs => rowScheduleIdeal c ws rs * rowRequestIdeal c ws r

theorem rowScheduleCode_length {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N))
    (hw : ∀ r ∈ rs, r.controls.length-2 ≤ ws.length) :
    (rowScheduleCode label c extra flag ws rs).length = rowScheduleCost label flag ws rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rowScheduleCode, List.flatMap_cons, List.length_append, rowScheduleCost,
      List.map_cons, List.sum_cons] at ih ⊢
    have hl : (rowRequestCode label c extra flag ws r).length = rowRequestCost label flag ws r :=
      patternControlledCode_length r.probability false false label c extra flag r.target
        r.controls r.pattern ws (hw r (by simp))
    exact congrArg₂ Nat.add hl (ih (fun t ht => hw t (by simp [ht])))

def RowScheduleValid {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N)) : Prop :=
  ∀ r ∈ rs, 0 ≤ r.probability ∧ r.probability ≤ 1 ∧ RowRequestLayout label c extra flag ws r

theorem rowScheduleCode_legal {q N : ℕ} (hq : 2 ≤ q) (label : Fin q → Fin N)
    (hinj : Function.Injective label) (c extra flag : Fin N) (ws : List (Fin N))
    (rs : List (RowRotationRequest N)) (hw : q-1 ≤ ws.length)
    (hv : RowScheduleValid label c extra flag ws rs) :
    finiteWordLegal N (rowScheduleCode label c extra flag ws rs) = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hl := (patternControlled_endpoint (R := Unit) r.probability hr.1 hr.2.1 hq false false
      label hinj c extra flag r.target r.controls r.pattern ws hr.2.2.1 hr.2.2.2.1 hw hr.2.2.2.2).1
    have ht := ih (fun t ht => hv t (by simp [ht]))
    change finiteWordLegal N (rowRequestCode label c extra flag ws r ++
      rowScheduleCode label c extra flag ws rs) = true
    simp only [finiteWordLegal, List.all_append]
    rw [show (rowRequestCode label c extra flag ws r).all (finiteCodeLegal N) = true from hl,
      show (rowScheduleCode label c extra flag ws rs).all (finiteCodeLegal N) = true from ht]
    rfl

/-- Arbitrary physical data/c inputs and finite reference; selector and extra
start zero. The actual prefix has no clean-output or support premise. -/
theorem rowSchedule_physical_reference_error {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (hq : 2 ≤ q) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag : Fin N) (ws : List (Fin N)) (rs : List (RowRotationRequest N))
    (hw : q-1 ≤ ws.length) (hv : RowScheduleValid label c extra flag ws rs) :
    ‖(workColumns flag ws (finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs) -
      rowScheduleIdeal c ws rs) * workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ (rs.length : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  induction rs with
  | nil => simp [rowScheduleCode, rowScheduleIdeal, finiteCodeWordMatrix, workColumns]
  | cons r rs ih =>
    have hr := hv r (by simp)
    have ht : RowScheduleValid label c extra flag ws rs := fun t ht => hv t (by simp [ht])
    have hi := rowRequestIdeal_invariants label c extra flag ws r hr.2.2 hr.1 hr.2.1
    have hQ : workMatrix flag ws (rowRequestIdeal c ws r) *
        (workZeroProjector label flag ws * workExtraProjector flag ws extra) =
        (workZeroProjector label flag ws * workExtraProjector flag ws extra) *
          workMatrix flag ws (rowRequestIdeal c ws r) := by
      rw [← Matrix.mul_assoc, hi.2.2.1, Matrix.mul_assoc, hi.2.2.2, ← Matrix.mul_assoc]
    have hV := (finite_code_word_determinant_invariant N _
      (rowScheduleCode_legal hq label hinj c extra flag ws rs hw ht)).1
    have hs := physical_hybrid_step_reference (R := R) flag ws
      (workZeroProjector label flag ws * workExtraProjector flag ws extra)
      (finiteCodeWordMatrix N (rowRequestCode label c extra flag ws r))
      (rowRequestIdeal c ws r)
      (finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs))
      (rowScheduleIdeal c ws rs) hi.2.1 hQ hV
      (workMatrix_unitary flag ws _ hi.1 hi.2.1)
    have he := (patternControlled_endpoint (R := R) r.probability hr.1 hr.2.1 hq false false
      label hinj c extra flag r.target r.controls r.pattern ws hr.2.2.1 hr.2.2.2.1 hw hr.2.2.2.2).2.2.2.2.2
    have hb := (add_le_add he (ih ht))
    have hcomp := hs.trans (by simpa only [rowRequestCode, rowRequestIdeal, Matrix.mul_assoc] using hb)
    simp only [rowScheduleCode, List.flatMap_cons, finiteWordMatrix_append, rowScheduleIdeal] at hcomp ⊢
    simpa only [Matrix.mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm] using hcomp


theorem rowScheduleCost_le {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N)) (maxControls : ℕ)
    (hw : q-1 ≤ ws.length) (hc : ∀ r ∈ rs, r.controls.length ≤ maxControls) :
    rowScheduleCost label flag ws rs ≤ rs.length *
      (2*(32*maxControls+1)+17*(36*q*(32*q+1)+134*q+186)) := by
  induction rs with
  | nil => simp [rowScheduleCost]
  | cons r rs ih =>
    have hr : rowRequestCost label flag ws r ≤
        2*(32*maxControls+1)+17*(36*q*(32*q+1)+134*q+186) := by
      have hp := patternCost_le r.controls r.pattern
      have ht := controlledRationalRotationCost_le r.probability false false label c extra flag r.target ws hw
      have hl := hc r (by simp)
      change 2*patternCost r.controls r.pattern +
        controlledRationalRotationCost r.probability false false label flag r.target ws ≤ _
      omega
    have ht := ih (fun t ht => hc t (by simp [ht]))
    simpa only [rowScheduleCost, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul, add_comm] using Nat.add_le_add hr ht

/-- The ideal product itself has the invariant input frame used in the
hybrid; this is proved from every concrete ideal request. -/
theorem rowScheduleIdeal_invariants {q N : ℕ} (label : Fin q → Fin N) (c extra flag : Fin N)
    (ws : List (Fin N)) (rs : List (RowRotationRequest N))
    (hv : RowScheduleValid label c extra flag ws rs) :
    rowScheduleIdeal c ws rs ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
    PreservesWork flag ws (rowScheduleIdeal c ws rs) ∧
    workMatrix flag ws (rowScheduleIdeal c ws rs) * workZeroProjector label flag ws =
      workZeroProjector label flag ws * workMatrix flag ws (rowScheduleIdeal c ws rs) ∧
    workMatrix flag ws (rowScheduleIdeal c ws rs) * workExtraProjector flag ws extra =
      workExtraProjector flag ws extra * workMatrix flag ws (rowScheduleIdeal c ws rs) := by
  induction rs with
  | nil =>
    refine ⟨(Matrix.unitaryGroup (Reg N) ℂ).one_mem, ?_, ?_, ?_⟩
    · intro x y hx hy
      have he : y ≠ x := fun he => hy (he ▸ hx)
      simp [rowScheduleIdeal, he]
    · simp [rowScheduleIdeal]
    · simp [rowScheduleIdeal]
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hi := rowRequestIdeal_invariants label c extra flag ws r hr.2.2 hr.1 hr.2.1
    have ht := ih (fun t ht => hv t (by simp [ht]))
    refine ⟨(Matrix.unitaryGroup (Reg N) ℂ).mul_mem ht.1 hi.1,
      preservesWork_mul flag ws _ _ ht.2.1 hi.2.1, ?_, ?_⟩
    · rw [rowScheduleIdeal, workMatrix_mul flag ws _ _ hi.2.1]
      exact (Commute.mul_left ht.2.2.1 hi.2.2.1).eq
    · rw [rowScheduleIdeal, workMatrix_mul flag ws _ _ hi.2.1]
      exact (Commute.mul_left ht.2.2.2 hi.2.2.2).eq


theorem rowSchedule_endpoint {R : Type*} [Fintype R] [DecidableEq R]
    {q N : ℕ} (hq : 2 ≤ q) (label : Fin q → Fin N) (hinj : Function.Injective label)
    (c extra flag : Fin N) (ws : List (Fin N)) (rs : List (RowRotationRequest N))
    (maxControls : ℕ) (hw : q-1 ≤ ws.length)
    (hv : RowScheduleValid label c extra flag ws rs)
    (hc : ∀ r ∈ rs, r.controls.length ≤ maxControls) :
    finiteWordLegal N (rowScheduleCode label c extra flag ws rs) = true ∧
    finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs) ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (rowScheduleCode label c extra flag ws rs)) = 0 ∧
    GateCount (finiteCodeCircuit N (rowScheduleCode label c extra flag ws rs)) = rowScheduleCost label flag ws rs ∧
    rowScheduleCost label flag ws rs ≤ rs.length *
      (2*(32*maxControls+1)+17*(36*q*(32*q+1)+134*q+186)) ∧
    ‖(workColumns flag ws (finiteCodeWordMatrix N (rowScheduleCode label c extra flag ws rs) -
      rowScheduleIdeal c ws rs) * workZeroProjector label flag ws * workExtraProjector flag ws extra) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ (rs.length : ℝ) * (12 / ((2^q : ℕ) : ℝ)) := by
  have hl := rowScheduleCode_legal hq label hinj c extra flag ws rs hw hv
  refine ⟨hl, (finite_code_word_determinant_invariant N _ hl).1,
    (finiteCodeCircuit_counts N _).1, ?_, rowScheduleCost_le label c extra flag ws rs maxControls hw hc,
    rowSchedule_physical_reference_error hq label hinj c extra flag ws rs hw hv⟩
  rw [(finiteCodeCircuit_counts N _).2, rowScheduleCode_length label c extra flag ws rs]
  intro r hr
  have h := (hv r hr).2.2.2.2
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

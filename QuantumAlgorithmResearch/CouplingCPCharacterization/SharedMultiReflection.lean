import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFlagControlEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionCheck
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Multi-reflection sequences on the shared register allocation

Sequential composition of outer-flag-controlled reflections on the shared
register allocation `sharedWidth s r q`, clean-frame intertwining on
`sharedFlagFrame s r q`, additive L2 operator-norm error under arbitrary
finite reference `⊗ₖ (1 : Matrix R R ℂ)`, and the bridge from
`RationalLDL` direction lists `List (Vector ℚ (2 ^ r))`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false
set_option maxHeartbeats 2500000

open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Multi-Reflection Sequence Word, Bill, and Ideal Product Matrix -/

/-- Concatenated finite gate-code word for a sequence of outer-flag-controlled
shared reflections. Under head-first execution semantics (`finiteWordMatrix_append`),
the head `v` of `v :: vs` is executed first (rightmost matrix factor). -/
def sharedOuterReflectionSeqWord (s r q : ℕ) (vs : List (List ℚ)) :
    List FiniteGateCode :=
  vs.flatMap (sharedOuterReflectionWord s r q)

@[simp] theorem sharedOuterReflectionSeqWord_nil (s r q : ℕ) :
    sharedOuterReflectionSeqWord s r q [] = [] := rfl

@[simp] theorem sharedOuterReflectionSeqWord_cons (s r q : ℕ)
    (v : List ℚ) (vs : List (List ℚ)) :
    sharedOuterReflectionSeqWord s r q (v :: vs) =
      sharedOuterReflectionWord s r q v ++ sharedOuterReflectionSeqWord s r q vs := rfl

theorem sharedOuterReflectionSeqWord_append (s r q : ℕ)
    (us vs : List (List ℚ)) :
    sharedOuterReflectionSeqWord s r q (us ++ vs) =
      sharedOuterReflectionSeqWord s r q us ++ sharedOuterReflectionSeqWord s r q vs := by
  simp [sharedOuterReflectionSeqWord, List.flatMap_append]

/-- Total elementary gate bill of `sharedOuterReflectionSeqWord s r q vs`. -/
def sharedOuterReflectionSeqBill (s r q : ℕ) (vs : List (List ℚ)) : ℕ :=
  (vs.map (sharedOuterReflectionBill s r q)).sum

@[simp] theorem sharedOuterReflectionSeqBill_nil (s r q : ℕ) :
    sharedOuterReflectionSeqBill s r q [] = 0 := rfl

@[simp] theorem sharedOuterReflectionSeqBill_cons (s r q : ℕ)
    (v : List ℚ) (vs : List (List ℚ)) :
    sharedOuterReflectionSeqBill s r q (v :: vs) =
      sharedOuterReflectionBill s r q v + sharedOuterReflectionSeqBill s r q vs := rfl

/-- Uniform upper bound on `sharedPreparationBill s r q v` when `v.length ≤ 2 ^ r`. -/
def sharedPreparationMaxBill (r q : ℕ) : ℕ :=
  (2 ^ r - 1) * (2 * (32 * r + 1) + 17 * (36 * q * (32 * q + 1) + 134 * q + 186)) +
    2 ^ r * (2 * (32 * r + 1) + 4)

/-- Uniform upper bound on `sharedReflectionBill s r q v` when `v.length ≤ 2 ^ r`. -/
def sharedReflectionMaxBill (r q : ℕ) : ℕ :=
  2 * sharedPreparationMaxBill r q + 4 * sharedPreparedCount r q +
    2 * mcxCost (sharedPreparedCount r q) + 4

/-- Uniform upper bound on `sharedOuterReflectionBill s r q v` when `v.length ≤ 2 ^ r`. -/
def sharedOuterReflectionMaxBill (r q : ℕ) : ℕ :=
  17 * sharedReflectionMaxBill r q

/-- Ideal product matrix for a sequence of outer-flag-controlled reflections,
matching the head-first execution order of `finiteWordMatrix_append` and
`RationalLDL.emittedProduct`. -/
noncomputable def sharedFlagControlledReflectionSeqMatrix (s r q : ℕ) :
    List (List ℚ) → Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ
  | [] => 1
  | v :: vs =>
    sharedFlagControlledReflectionSeqMatrix s r q vs *
      sharedFlagControlledReflectionMatrix s r q v

@[simp] theorem sharedFlagControlledReflectionSeqMatrix_nil (s r q : ℕ) :
    sharedFlagControlledReflectionSeqMatrix s r q [] = 1 := rfl

@[simp] theorem sharedFlagControlledReflectionSeqMatrix_cons (s r q : ℕ)
    (v : List ℚ) (vs : List (List ℚ)) :
    sharedFlagControlledReflectionSeqMatrix s r q (v :: vs) =
      sharedFlagControlledReflectionSeqMatrix s r q vs *
        sharedFlagControlledReflectionMatrix s r q v := rfl

@[simp] theorem sharedFlagControlledReflectionSeqMatrix_singleton (s r q : ℕ) (v : List ℚ) :
    sharedFlagControlledReflectionSeqMatrix s r q [v] =
      sharedFlagControlledReflectionMatrix s r q v := by
  simp [sharedFlagControlledReflectionSeqMatrix]

theorem sharedFlagControlledReflectionSeqMatrix_append (s r q : ℕ)
    (us vs : List (List ℚ)) :
    sharedFlagControlledReflectionSeqMatrix s r q (us ++ vs) =
      sharedFlagControlledReflectionSeqMatrix s r q vs *
        sharedFlagControlledReflectionSeqMatrix s r q us := by
  induction us with
  | nil => simp [sharedFlagControlledReflectionSeqMatrix]
  | cons u us ih =>
    simp only [List.cons_append, sharedFlagControlledReflectionSeqMatrix_cons, ih,
      Matrix.mul_assoc]

theorem sharedOuterReflectionSeq_legal (s r q : ℕ) (vs : List (List ℚ)) :
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simpa only [sharedOuterReflectionSeqWord_cons, finiteWordLegal,
      List.all_append, Bool.and_eq_true] using
      And.intro (sharedOuterReflection_endpoint s r q v).1 ih

theorem sharedOuterReflectionSeq_unitary (s r q : ℕ) (vs : List (List ℚ)) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
  (finite_code_word_determinant_invariant _ _ (sharedOuterReflectionSeq_legal s r q vs)).1

theorem sharedFlagControlledReflectionSeq_unitary (s r q : ℕ) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    sharedFlagControlledReflectionSeqMatrix s r q vs ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  induction vs with
  | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | cons v vs ih =>
    have hv := hvs v (by simp)
    have htail : ∀ u ∈ vs, u.length ≤ 2 ^ r ∧ ∃ x ∈ u, x ≠ 0 :=
      fun u hu => hvs u (by simp [hu])
    exact (Matrix.unitaryGroup _ ℂ).mul_mem (ih htail)
      (sharedFlagControlledReflection_unitary s r q v hv.1 hv.2)

theorem sharedOuterReflectionSeqWord_length (s r q : ℕ) (vs : List (List ℚ)) :
    (sharedOuterReflectionSeqWord s r q vs).length =
      sharedOuterReflectionSeqBill s r q vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : (sharedOuterReflectionWord s r q v).length =
        sharedOuterReflectionBill s r q v := by
      have h := (sharedOuterReflection_endpoint s r q v).2.2.2.1
      rwa [(finiteCodeCircuit_counts _ _).2] at h
    simp only [sharedOuterReflectionSeqWord_cons, List.length_append,
      sharedOuterReflectionSeqBill_cons, hv, ih]

theorem sharedOuterReflectionSeq_queryCount (s r q : ℕ) (vs : List (List ℚ)) :
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedOuterReflectionSeqWord s r q vs)) = 0 :=
  (finiteCodeCircuit_counts _ _).1

theorem sharedOuterReflectionSeqBill_eq (s r q : ℕ) (vs : List (List ℚ)) :
    GateCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedOuterReflectionSeqWord s r q vs)) =
      sharedOuterReflectionSeqBill s r q vs := by
  rw [(finiteCodeCircuit_counts _ _).2, sharedOuterReflectionSeqWord_length]

theorem sharedOuterReflectionBill_le (s r q : ℕ) (v : List ℚ) (hv : v.length ≤ 2 ^ r) :
    sharedOuterReflectionBill s r q v ≤ sharedOuterReflectionMaxBill r q := by
  have hprep : sharedPreparationBill s r q v ≤ sharedPreparationMaxBill r q := by
    refine (sharedPreparationBill_le s r q v).trans ?_
    unfold sharedPreparationMaxBill
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _
  have hrefl : sharedReflectionBill s r q v ≤ sharedReflectionMaxBill r q := by
    unfold sharedReflectionBill sharedReflectionMaxBill
    omega
  exact ((sharedOuterReflection_endpoint s r q v).2.2.2.2.1).trans
    (Nat.mul_le_mul_left 17 hrefl)

theorem sharedOuterReflectionSeqBill_le (s r q : ℕ) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r) :
    sharedOuterReflectionSeqBill s r q vs ≤
      vs.length * sharedOuterReflectionMaxBill r q := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := sharedOuterReflectionBill_le s r q v (hvs v (by simp))
    have htail := ih (fun u hu => hvs u (by simp [hu]))
    simp only [sharedOuterReflectionSeqBill_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/-! ## Part 2: Clean-Frame Preservation and `t`-Reflection Sequence Error -/

/-- Every prepared register state `sharedRegister s r q outer j` is clean on
the fresh reflection work frame `(sharedReflectFlag s r q, sharedFreshWork s r q)`. -/
theorem sharedRegister_cleanFresh (s r q outer j : ℕ) :
    CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (sharedRegister s r q outer j) := by
  rw [sharedFresh_clean_iff]
  intro w hw
  exact sharedRegister_aux s r q outer j w (by unfold sharedPreparedCount at hw; omega)

/-- Every row of `sharedDirectionMatrix s r q v` outside `CleanWorkFrame` is zero. -/
theorem sharedDirectionMatrix_not_clean (s r q : ℕ) (v : List ℚ)
    (y : Reg (sharedWidth s r q)) (a : Fin (2 ^ s))
    (hy : ¬ CleanWorkFrame (sharedReflectFlag s r q) (sharedFreshWork s r q) y) :
    sharedDirectionMatrix s r q v y a = 0 := by
  unfold sharedDirectionMatrix
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  have hne : y ≠ sharedRegister s r q a.val j :=
    fun h => hy (h ▸ sharedRegister_cleanFresh s r q a.val j)
  simp [Qatlib.Foundations.PureStateMath.Ket, hne]

/-- The ideal direction reflection preserves the fresh reflection work frame. -/
theorem sharedDirectionReflection_preservesFresh (s r q : ℕ) (v : List ℚ) :
    PreservesWork (sharedReflectFlag s r q) (sharedFreshWork s r q)
      (sharedDirectionReflectionMatrix s r q v) := by
  intro x y hx hy
  have hne : y ≠ x := fun h => hy (h ▸ hx)
  have hrow : (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ) y x = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    rw [sharedDirectionMatrix_not_clean s r q v y a hy, zero_mul]
  simp [sharedDirectionReflectionMatrix, hne, hrow]

/-- Intertwining of `sharedDirectionReflectionMatrix` with `sharedFreshColumns`. -/
theorem sharedDirectionReflection_mul_freshColumns (s r q : ℕ) (v : List ℚ) :
    sharedDirectionReflectionMatrix s r q v * sharedFreshColumns s r q =
      sharedFreshColumns s r q *
        workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
          (sharedDirectionReflectionMatrix s r q v) := by
  rw [sharedFreshColumns_mul,
    ← Matrix.one_mul (sharedDirectionReflectionMatrix s r q v),
    workColumns_mul_right _ _ 1 _ (sharedDirectionReflection_preservesFresh s r q v),
    Matrix.one_mul]
  rfl

/-- Intertwining of `sharedFlagReflectionMatrix` with `sharedFlagFrame`. -/
theorem sharedFlagReflection_intertwine (s r q : ℕ) (v : List ℚ) :
    sharedFlagReflectionMatrix s r q v * sharedFlagFrame s r q =
      sharedFlagFrame s r q *
        (workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
          (sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  calc sharedFlagReflectionMatrix s r q v * sharedFlagFrame s r q
      = sharedSectorCopy (sharedOuterFlag s r q) *
          (sharedDirectionReflectionMatrix s r q v ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
          (((sharedSectorCopy (sharedOuterFlag s r q))ᴴ *
            sharedSectorCopy (sharedOuterFlag s r q)) *
            (sharedFreshColumns s r q ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
        simp only [sharedFlagReflectionMatrix, sharedFlagFrame, Matrix.mul_assoc]
    _ = sharedSectorCopy (sharedOuterFlag s r q) *
          ((sharedDirectionReflectionMatrix s r q v * sharedFreshColumns s r q) ⊗ₖ
            (1 : Matrix Bool Bool ℂ)) := by
        rw [sharedSectorCopy_range _ _ (sharedFreshColumns_outer_zero s r q),
          Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = sharedSectorCopy (sharedOuterFlag s r q) *
          ((sharedFreshColumns s r q *
            workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
              (sharedDirectionReflectionMatrix s r q v)) ⊗ₖ
            ((1 : Matrix Bool Bool ℂ) * (1 : Matrix Bool Bool ℂ))) := by
        rw [sharedDirectionReflection_mul_freshColumns, Matrix.one_mul]
    _ = sharedFlagFrame s r q *
          (workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
            (sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
        rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← sharedFlagFrame]

/-- Reduced clean-frame operator on `WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool`
induced by `sharedFlagControlledReflectionMatrix s r q v`. -/
noncomputable def sharedFlagControlledFrameMatrix (s r q : ℕ) (v : List ℚ) :
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool)
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool) ℂ :=
  fun q' p =>
    if p.2 then
      (workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
        (sharedDirectionReflectionMatrix s r q v) ⊗ₖ (1 : Matrix Bool Bool ℂ)) q' p
    else (1 : Matrix _ _ ℂ) q' p

/-- Exact clean-frame intertwining: `sharedFlagControlledReflectionMatrix` maps
`sharedFlagFrame` to `sharedFlagFrame` times `sharedFlagControlledFrameMatrix`. -/
theorem sharedFlagControlledReflection_intertwine (s r q : ℕ) (v : List ℚ) :
    sharedFlagControlledReflectionMatrix s r q v * sharedFlagFrame s r q =
      sharedFlagFrame s r q * sharedFlagControlledFrameMatrix s r q v := by
  ext y ⟨a, b⟩
  rw [sharedFlagFrame_mul]
  cases b
  · simp [sharedFlagControlledReflectionMatrix, sharedFlagControlledFrameMatrix,
      Matrix.mul_apply, sharedFlagFrame_entry, Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply]
  · have h := congrArg (fun M => M y (a, true)) (sharedFlagReflection_intertwine s r q v)
    rw [sharedFlagFrame_mul] at h
    simpa [sharedFlagControlledReflectionMatrix, sharedFlagControlledFrameMatrix,
      Matrix.mul_apply] using h

/-- The reduced frame operator `sharedFlagControlledFrameMatrix` is an isometry
(hence unitary on the finite clean-frame basis). -/
theorem sharedFlagControlledFrameMatrix_isometry (s r q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2 ^ r) (hv : ∃ x ∈ v, x ≠ 0) :
    (sharedFlagControlledFrameMatrix s r q v)ᴴ *
      sharedFlagControlledFrameMatrix s r q v = 1 := by
  let U := sharedFlagControlledReflectionMatrix s r q v
  let F := sharedFlagFrame s r q
  let B := sharedFlagControlledFrameMatrix s r q v
  have hF : Fᴴ * F = 1 := sharedFlagFrame_isometry s r q
  have hU : Uᴴ * U = 1 :=
    Unitary.star_mul_self_of_mem (sharedFlagControlledReflection_unitary s r q v hs hv)
  have hUF : U * F = F * B := sharedFlagControlledReflection_intertwine s r q v
  calc Bᴴ * B = Bᴴ * (Fᴴ * F) * B := by rw [hF, Matrix.mul_one]
    _ = (F * B)ᴴ * (F * B) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (U * F)ᴴ * (U * F) := by rw [hUF]
    _ = Fᴴ * (Uᴴ * U) * F := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, hF]

theorem sharedFlagControlledFrameMatrix_reference_norm
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (v : List ℚ) (hs : v.length ≤ 2 ^ r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖sharedFlagControlledFrameMatrix s r q v ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 :=
  sharedIsometry_reference_norm _ (sharedFlagControlledFrameMatrix_isometry s r q v hs hv)

/-- When `r = 0`, the MSB prefix schedule is empty and the signed preparation
is exact on `sharedInput`. -/
private theorem sharedPreparation_eq_direction_of_r_zero (s q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2 ^ 0) (hv : ∃ x ∈ v, x ≠ 0) :
    finiteCodeWordMatrix (sharedWidth s 0 q) (sharedPreparationWord s 0 q v) *
      sharedInput s 0 q = sharedDirectionMatrix s 0 q v := by
  have hsched : rowPrefixSchedule (directionMass v) 0 = [] := rfl
  have huns : sharedUnsignedWord s 0 q v = [] := by
    simp [sharedUnsignedWord, hsched, sharedLower]
  have hprep : finiteCodeWordMatrix (sharedWidth s 0 q) (sharedPreparationWord s 0 q v) =
      sharedSignedIdeal v s 0 q := by
    rw [sharedPreparationWord_split, huns, List.nil_append, sharedSignedIdeal, hsched]
    simp [sharedScheduleIdeal]
  rw [hprep, sharedSignedIdeal_mul_input s 0 q v hs hv]

/-- When `r = 0`, the outer-controlled reflection coincides with its ideal target
on `sharedFlagFrame` for every `q`. -/
private theorem sharedFlagControlledReflection_zero_of_r_zero (s q : ℕ) (v : List ℚ)
    (hs : v.length ≤ 2 ^ 0) (hv : ∃ x ∈ v, x ≠ 0) :
    (finiteCodeWordMatrix (sharedWidth s 0 q) (sharedOuterReflectionWord s 0 q v) -
      sharedFlagControlledReflectionMatrix s 0 q v) * sharedFlagFrame s 0 q = 0 := by
  rw [sharedFlagControlledReflection_factor]
  have hu := sharedReflection_outside_spectator s 0 q v (sharedOuterFlag s 0 q) (le_refl _)
  have he := sharedSectorCopy_error (sharedOuterFlag s 0 q)
    (finiteCodeWordMatrix (sharedWidth s 0 q) (sharedReflectionWord s 0 q v))
    (sharedDirectionReflectionMatrix s 0 q v) (sharedFreshColumns s 0 q) hu.1 hu.2
    (sharedFreshColumns_outer_zero s 0 q)
  change ((_ - sharedSectorCopy _ * (_ ⊗ₖ _) * (sharedSectorCopy _)ᴴ) *
    (sharedSectorCopy _ * (_ ⊗ₖ _))) * _ = 0
  rw [he, sharedFreshColumns_mul]
  have hact := sharedReflection_actual_projector_columns s 0 q v
  dsimp only at hact
  rw [sharedPreparation_eq_direction_of_r_zero s q v hs hv,
    ← sharedDirectionReflectionMatrix] at hact
  rw [hact]
  simp

/-- Single outer-controlled reflection error bound valid for every `q : ℕ`
(extending `sharedFlagControlledReflection_error` from `2 ≤ q` to all `q`). -/
theorem sharedFlagControlledReflection_error_all
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (v : List ℚ) (hs : v.length ≤ 2 ^ r) (hv : ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
        sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))) := by
  by_cases hq : 2 ≤ q
  · exact sharedFlagControlledReflection_error s r q hq v hs hv
  · by_cases hr : r = 0
    · subst hr
      rw [sharedFlagControlledReflection_zero_of_r_zero s q v hs hv,
        Matrix.zero_kronecker, norm_zero]
      positivity
    · let W := finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v)
      let U := sharedFlagControlledReflectionMatrix s r q v
      let F := sharedFlagFrame s r q
      have hW : Wᴴ * W = 1 :=
        Unitary.star_mul_self_of_mem (sharedOuterReflection_endpoint s r q v).2.1
      have hU : Uᴴ * U = 1 :=
        Unitary.star_mul_self_of_mem (sharedFlagControlledReflection_unitary s r q v hs hv)
      have hF : Fᴴ * F = 1 := sharedFlagFrame_isometry s r q
      have hWF : (W * F)ᴴ * (W * F) = 1 := by
        calc (W * F)ᴴ * (W * F) = Fᴴ * (Wᴴ * W) * F := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hW, Matrix.mul_one, hF]
      have hUF : (U * F)ᴴ * (U * F) = 1 := by
        calc (U * F)ᴴ * (U * F) = Fᴴ * (Uᴴ * U) * F := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hU, Matrix.mul_one, hF]
      have hnorm : ‖((W - U) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 2 := by
        have hsub : ((W - U) * F) ⊗ₖ (1 : Matrix R R ℂ) =
            (W * F) ⊗ₖ (1 : Matrix R R ℂ) - (U * F) ⊗ₖ (1 : Matrix R R ℂ) := by
          rw [Matrix.sub_mul]
          ext ⟨i, α⟩ ⟨j, β⟩
          simp [Matrix.kroneckerMap_apply, sub_mul]
        rw [hsub]
        have h1 := sharedIsometry_reference_norm (R := R) (W * F) hWF
        have h2 := sharedIsometry_reference_norm (R := R) (U * F) hUF
        exact (norm_sub_le _ _).trans (by linarith)
      have hr1 : 1 ≤ 2 ^ r - 1 := by
        have hp : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrR : (1 : ℝ) ≤ ((2 ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast hr1
      have hq1 : 2 ^ q ≤ 2 := by
        have hp : 2 ^ q ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hqR : ((2 ^ q : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hq1
      have hqpos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
      have hdiv : (6 : ℝ) ≤ 12 / ((2 ^ q : ℕ) : ℝ) := by
        rw [le_div_iff₀ hqpos]
        linarith
      have hprod : (6 : ℝ) ≤ ((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)) := by
        nlinarith
      exact hnorm.trans (by linarith)

/-- General clean-frame hybrid step for a product on `sharedFlagFrame`. -/
theorem sharedFlagFrame_hybrid_step
    {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (W_seq U_seq W_step U_step : Matrix I I ℂ) (F : Matrix I J ℂ) (B_step : Matrix J J ℂ)
    (hW_seq : W_seqᴴ * W_seq = 1) (hB_step : B_stepᴴ * B_step = 1)
    (hinter : U_step * F = F * B_step) :
    ‖((W_seq * W_step - U_seq * U_step) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ‖((W_step - U_step) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ +
        ‖((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ := by
  have hsplit : (W_seq * W_step - U_seq * U_step) * F =
      W_seq * ((W_step - U_step) * F) + ((W_seq - U_seq) * F) * B_step := by
    calc (W_seq * W_step - U_seq * U_step) * F
        = W_seq * (W_step * F) - U_seq * (U_step * F) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (W_seq * (W_step * F) - W_seq * (U_step * F)) +
            (W_seq * (U_step * F) - U_seq * (U_step * F)) := by
          abel
      _ = W_seq * ((W_step - U_step) * F) + (W_seq - U_seq) * (U_step * F) := by
          rw [Matrix.sub_mul W_step U_step F, Matrix.mul_sub W_seq (W_step * F) (U_step * F),
            Matrix.sub_mul W_seq U_seq (U_step * F)]
      _ = W_seq * ((W_step - U_step) * F) + ((W_seq - U_seq) * F) * B_step := by
          rw [hinter, ← Matrix.mul_assoc (W_seq - U_seq) F B_step]
  have hk1 : (W_seq * ((W_step - U_step) * F)) ⊗ₖ (1 : Matrix R R ℂ) =
      (W_seq ⊗ₖ (1 : Matrix R R ℂ)) * (((W_step - U_step) * F) ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul W_seq ((W_step - U_step) * F)
        (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hk2 : (((W_seq - U_seq) * F) * B_step) ⊗ₖ (1 : Matrix R R ℂ) =
      (((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)) * (B_step ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul ((W_seq - U_seq) * F) B_step
        (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hadd : (W_seq * ((W_step - U_step) * F) + ((W_seq - U_seq) * F) * B_step) ⊗ₖ
      (1 : Matrix R R ℂ) =
      (W_seq * ((W_step - U_step) * F)) ⊗ₖ (1 : Matrix R R ℂ) +
        (((W_seq - U_seq) * F) * B_step) ⊗ₖ (1 : Matrix R R ℂ) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp [Matrix.kroneckerMap_apply, add_mul]
  rw [hsplit, hadd, hk1, hk2]
  have h1 : ‖(W_seq ⊗ₖ (1 : Matrix R R ℂ)) * (((W_step - U_step) * F) ⊗ₖ (1 : Matrix R R ℂ))‖ ≤
      ‖((W_step - U_step) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (sharedIsometry_reference_norm W_seq hW_seq))
  have h2 : ‖(((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)) * (B_step ⊗ₖ (1 : Matrix R R ℂ))‖ ≤
      ‖((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (sharedIsometry_reference_norm B_step hB_step))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Accumulated physical/reference operator-norm error of a sequence of
outer-flag-controlled reflections on `sharedFlagFrame s r q`. -/
theorem sharedFlagControlledReflectionSeq_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 0 < q) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
        sharedFlagControlledReflectionSeqMatrix s r q vs) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤
      (vs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  let _ := hq
  induction vs with
  | nil =>
    simp [sharedOuterReflectionSeqWord, sharedFlagControlledReflectionSeqMatrix,
      finiteCodeWordMatrix]
  | cons v vs ih =>
    have hv := hvs v (by simp)
    have htail : ∀ u ∈ vs, u.length ≤ 2 ^ r ∧ ∃ x ∈ u, x ≠ 0 :=
      fun u hu => hvs u (by simp [hu])
    have hW_seq : (finiteCodeWordMatrix (sharedWidth s r q)
        (sharedOuterReflectionSeqWord s r q vs))ᴴ *
        finiteCodeWordMatrix (sharedWidth s r q)
          (sharedOuterReflectionSeqWord s r q vs) = 1 :=
      Unitary.star_mul_self_of_mem (sharedOuterReflectionSeq_unitary s r q vs)
    have hB_step := sharedFlagControlledFrameMatrix_isometry s r q v hv.1 hv.2
    have hinter := sharedFlagControlledReflection_intertwine s r q v
    have hstep := sharedFlagFrame_hybrid_step (R := R)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs))
      (sharedFlagControlledReflectionSeqMatrix s r q vs)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v))
      (sharedFlagControlledReflectionMatrix s r q v)
      (sharedFlagFrame s r q)
      (sharedFlagControlledFrameMatrix s r q v)
      hW_seq hB_step hinter
    have herr_v := sharedFlagControlledReflection_error_all (R := R) s r q v hv.1 hv.2
    have herr_vs := ih htail
    simp only [sharedOuterReflectionSeqWord_cons, finiteWordMatrix_append,
      sharedFlagControlledReflectionSeqMatrix_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    calc ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) *
            finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
            sharedFlagControlledReflectionSeqMatrix s r q vs *
              sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
            (1 : Matrix R R ℂ)‖
        ≤ ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionWord s r q v) -
            sharedFlagControlledReflectionMatrix s r q v) * sharedFlagFrame s r q) ⊗ₖ
            (1 : Matrix R R ℂ)‖ +
          ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
            sharedFlagControlledReflectionSeqMatrix s r q vs) * sharedFlagFrame s r q) ⊗ₖ
            (1 : Matrix R R ℂ)‖ := hstep
      _ ≤ 4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))) +
          (vs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) :=
        add_le_add herr_v herr_vs
      _ = ((vs.length : ℝ) + 1) *
          (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by ring

/-! ## Part 3: Bridging `RationalLDL` Direction Lists to `List (List ℚ)` -/

/-- Convert a list of `Vector ℚ (2 ^ r)` Householder directions from `RationalLDL`
into `List (List ℚ)` inputs for `sharedOuterReflectionSeqWord`. -/
def rationalBlockDirections (r : ℕ) (dirs : List (Vector ℚ (2 ^ r))) : List (List ℚ) :=
  dirs.map Vector.toList

@[simp] theorem rationalBlockDirections_nil (r : ℕ) :
    rationalBlockDirections r [] = [] := rfl

@[simp] theorem rationalBlockDirections_cons (r : ℕ)
    (d : Vector ℚ (2 ^ r)) (dirs : List (Vector ℚ (2 ^ r))) :
    rationalBlockDirections r (d :: dirs) =
      d.toList :: rationalBlockDirections r dirs := rfl

@[simp] theorem rationalBlockDirections_length (r : ℕ)
    (dirs : List (Vector ℚ (2 ^ r))) :
    (rationalBlockDirections r dirs).length = dirs.length := by
  simp [rationalBlockDirections]

/-- Every `d : Vector ℚ m` converts to a list of exact length `m`. -/
theorem vector_toList_length {m : ℕ} (d : Vector ℚ m) :
    d.toList.length = m := by
  rcases d with ⟨⟨xs⟩, hlen⟩
  simpa [Vector.toList, Array.size] using hlen

theorem vector_toList_length_le {m : ℕ} (d : Vector ℚ m) :
    d.toList.length ≤ m :=
  (vector_toList_length d).le

/-- Every safe direction `d : Vector ℚ m` with `(1 / 2 : ℚ) ≤ ∑ j, (d.get j) ^ 2`
has at least one nonzero coordinate in `d.toList`. -/
theorem vector_toList_exists_ne_zero {m : ℕ} (d : Vector ℚ m)
    (hd : (1 / 2 : ℚ) ≤ ∑ j : Fin m, (d.get j) ^ 2) :
    ∃ x ∈ d.toList, x ≠ 0 := by
  have hex : ∃ j : Fin m, d.get j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : (∑ j : Fin m, (d.get j) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hall j]
    linarith
  obtain ⟨j, hj_ne⟩ := hex
  rcases d with ⟨⟨xs⟩, hlen⟩
  have hj_lt : j.val < xs.length := by
    have hxs : xs.length = m := by simpa [Array.size] using hlen
    exact j.isLt.trans_eq hxs.symm
  refine ⟨xs[j.val], List.mem_iff_getElem.mpr ⟨j.val, hj_lt, rfl⟩, ?_⟩
  simpa [Vector.get] using hj_ne

/-- Every direction in `rationalBlockDirections r dirs` satisfies the length and
nonzero-entry premises required by `sharedFlagControlledReflectionSeq_error`. -/
theorem rationalBlockDirections_valid (r : ℕ) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    ∀ v ∈ rationalBlockDirections r dirs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0 := by
  intro v hv
  obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hv
  exact ⟨vector_toList_length_le d, vector_toList_exists_ne_zero d (hdirs d hd_mem)⟩

/-- Multi-reflection physical/reference error bound for `RationalLDL` direction lists. -/
theorem sharedRationalDirections_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 0 < q) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q)
          (sharedOuterReflectionSeqWord s r q (rationalBlockDirections r dirs)) -
        sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs)) *
          sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      (dirs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  simpa only [rationalBlockDirections_length] using
    sharedFlagControlledReflectionSeq_error (R := R) s r q hq
      (rationalBlockDirections r dirs)
      (rationalBlockDirections_valid r dirs hdirs)

/-- Specialised multi-reflection error bound when `dirs.length ≤ 2 * 2 ^ r`. -/
theorem sharedRationalDirections_error_le_two_pow
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 0 < q) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (hlen : dirs.length ≤ 2 * 2 ^ r) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q)
          (sharedOuterReflectionSeqWord s r q (rationalBlockDirections r dirs)) -
        sharedFlagControlledReflectionSeqMatrix s r q (rationalBlockDirections r dirs)) *
          sharedFlagFrame s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      ((2 * 2 ^ r : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  refine (sharedRationalDirections_error (R := R) s r q hq dirs hdirs).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast hlen
  · positivity

/-- Complete endpoint for a `RationalLDL` direction list on the shared register
allocation: legality, unitarity of actual and ideal products, zero queries,
exact gate bill, uniform gate bound, and full physical/reference error bound. -/
theorem sharedRationalDirections_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hq : 0 < q) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    let vs := rationalBlockDirections r dirs
    finiteWordLegal (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    sharedFlagControlledReflectionSeqMatrix s r q vs ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedOuterReflectionSeqWord s r q vs)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedOuterReflectionSeqWord s r q vs)) =
      sharedOuterReflectionSeqBill s r q vs ∧
    sharedOuterReflectionSeqBill s r q vs ≤
      dirs.length * sharedOuterReflectionMaxBill r q ∧
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) -
        sharedFlagControlledReflectionSeqMatrix s r q vs) * sharedFlagFrame s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤
      (dirs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  dsimp only
  have hvalid := rationalBlockDirections_valid r dirs hdirs
  refine ⟨sharedOuterReflectionSeq_legal s r q _,
    sharedOuterReflectionSeq_unitary s r q _,
    sharedFlagControlledReflectionSeq_unitary s r q _ hvalid,
    sharedOuterReflectionSeq_queryCount s r q _,
    sharedOuterReflectionSeqBill_eq s r q _,
    ?_,
    sharedRationalDirections_error (R := R) s r q hq dirs hdirs⟩
  simpa only [rationalBlockDirections_length] using
    sharedOuterReflectionSeqBill_le s r q (rationalBlockDirections r dirs)
      (fun v hv => (hvalid v hv).1)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

export QuantumAlgorithmResearch.CouplingCPCharacterization.General (
  sharedOuterReflectionSeqWord
  sharedOuterReflectionSeqWord_nil
  sharedOuterReflectionSeqWord_cons
  sharedOuterReflectionSeqWord_append
  sharedOuterReflectionSeqBill
  sharedOuterReflectionSeqBill_nil
  sharedOuterReflectionSeqBill_cons
  sharedPreparationMaxBill
  sharedReflectionMaxBill
  sharedOuterReflectionMaxBill
  sharedFlagControlledReflectionSeqMatrix
  sharedFlagControlledReflectionSeqMatrix_nil
  sharedFlagControlledReflectionSeqMatrix_cons
  sharedFlagControlledReflectionSeqMatrix_singleton
  sharedFlagControlledReflectionSeqMatrix_append
  sharedOuterReflectionSeq_legal
  sharedOuterReflectionSeq_unitary
  sharedFlagControlledReflectionSeq_unitary
  sharedOuterReflectionSeqWord_length
  sharedOuterReflectionSeq_queryCount
  sharedOuterReflectionSeqBill_eq
  sharedOuterReflectionBill_le
  sharedOuterReflectionSeqBill_le
  sharedRegister_cleanFresh
  sharedDirectionMatrix_not_clean
  sharedDirectionReflection_preservesFresh
  sharedDirectionReflection_mul_freshColumns
  sharedFlagReflection_intertwine
  sharedFlagControlledFrameMatrix
  sharedFlagControlledReflection_intertwine
  sharedFlagControlledFrameMatrix_isometry
  sharedFlagControlledFrameMatrix_reference_norm
  sharedFlagControlledReflection_error_all
  sharedFlagFrame_hybrid_step
  sharedFlagControlledReflectionSeq_error
  rationalBlockDirections
  rationalBlockDirections_nil
  rationalBlockDirections_cons
  rationalBlockDirections_length
  vector_toList_length
  vector_toList_length_le
  vector_toList_exists_ne_zero
  rationalBlockDirections_valid
  sharedRationalDirections_error
  sharedRationalDirections_error_le_two_pow
  sharedRationalDirections_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

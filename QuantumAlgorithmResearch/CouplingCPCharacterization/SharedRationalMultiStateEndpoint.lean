import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalBlockEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalGramEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # State-selected shared block wrapper and multi-state compilation endpoint

This module wraps the outer-flag-controlled multi-reflection sequence
(`SharedMultiReflection`, `SharedRationalBlockEndpoint`) in a paid outer-system
pattern test and uncompute on `sharedOuterSystem s r q` so that each compiled
completion block `x : Fin n` acts selectively on the `s`-bit outer state register:

1. `sharedOuterSystem`, `sharedOuterSystem_pattern_nodup`, and
   `patternMatches_sharedOuterSystem_sharedRegister`:
   The `s`-wire outer state segment `0 .. s - 1` is disjoint from `sharedOuterFlag`
   and `sharedReflectWork`, and `patternMatches (sharedOuterSystem s r q) x_val`
   selects `sharedRegister s r q a j` if and only if `a = x_val`.
2. `sharedStateSelectedBlockWord`, `sharedStateSelectedBlockIdealMatrix`, and
   `sharedStateSelectedBlockIdealMatrix_column_endpoint`:
   Conjugating `sharedFlagControlledReflectionSeqMatrix` by `patternMatrix` prepares
   the `emittedProduct` superposition on `sharedRegister s r q o.val j.val` (with
   `sharedOuterFlag` restored to `false`) when `o.val = x_val`, and acts as the
   identity when `o.val ≠ x_val`.
3. `sharedOuterPatternEmbed`, `patternMatrix_mul_sharedFreshColumns`,
   `sharedStateSelectedBlock_error`, and `sharedStateSelectedCompiledBlock_endpoint`:
   On the clean fresh reflection frame `sharedFreshColumns s r q`, the paid pattern
   test factors through `sharedFlagFrame s r q` via the isometry `sharedOuterPatternEmbed`,
   preserving the multi-reflection L2 operator-norm error bound and yielding the
   complete state-selected compiled block endpoint with error `≤ 1 / (2 : ℝ) ^ (k + 2)`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Outer-System Wire Segment and Pattern Matching on `sharedRegister` -/

/-- The `s`-wire outer state segment `0 .. s - 1` in `Reg (sharedWidth s r q)`. -/
def sharedOuterSystem (s r q : ℕ) : List (Fin (sharedWidth s r q)) :=
  sharedSegment (sharedWidth s r q) 0 s (by unfold sharedWidth; omega)

@[simp] theorem sharedOuterSystem_length (s r q : ℕ) :
    (sharedOuterSystem s r q).length = s :=
  sharedSegment_length _ _ _ _

theorem sharedOuterSystem_nodup (s r q : ℕ) :
    (sharedOuterSystem s r q).Nodup :=
  sharedSegment_nodup _ _ _ _

theorem sharedOuterSystem_mem (s r q : ℕ) (w : Fin (sharedWidth s r q)) :
    w ∈ sharedOuterSystem s r q ↔ w.val < s := by
  rw [sharedOuterSystem, sharedSegment_mem]
  omega

theorem sharedOuterSystem_getElem (s r q i : ℕ)
    (hi : i < (sharedOuterSystem s r q).length) :
    ((sharedOuterSystem s r q)[i]'hi).val = i := by
  simp [sharedOuterSystem, sharedSegment]

theorem sharedRegister_outerSystem (s r q outer value i : ℕ)
    (hi : i < (sharedOuterSystem s r q).length) :
    sharedRegister s r q outer value ((sharedOuterSystem s r q)[i]'hi) =
      outer.testBit i := by
  have hi' : i < s := by simpa using hi
  have hval : ((sharedOuterSystem s r q)[i]'hi).val = i :=
    sharedOuterSystem_getElem s r q i hi
  have hlt : ((sharedOuterSystem s r q)[i]'hi).val < s := by omega
  rw [sharedRegister_outer s r q outer value _ hlt, hval]

/-- `sharedOuterFlag`, `sharedOuterSystem`, and `sharedReflectWork` occupy
pairwise disjoint wire segments for all `s, r, q : ℕ`. -/
theorem sharedOuterSystem_pattern_nodup (s r q : ℕ) :
    (sharedOuterFlag s r q ::
      (sharedOuterSystem s r q ++ sharedReflectWork s r q)).Nodup := by
  have hmem (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedOuterSystem s r q) :
      w.val < s := (sharedOuterSystem_mem s r q w).mp hw
  have hrmem (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedReflectWork s r q) :
      s + sharedPreparedCount r q + 1 ≤ w.val ∧
        w.val < s + sharedPreparedCount r q + 1 + sharedReflectWorkCount r q :=
    (sharedSegment_mem _ w).mp hw
  apply List.nodup_cons.mpr
  refine ⟨?_, List.nodup_append.mpr ⟨sharedOuterSystem_nodup s r q, sharedSegment_nodup _ _ _ _, ?_⟩⟩
  · intro hm
    rcases List.mem_append.mp hm with ho | hr
    · have h := hmem _ ho
      dsimp [sharedOuterFlag] at h
      omega
    · have h := (hrmem _ hr).2
      dsimp [sharedOuterFlag] at h
      omega
  · intro w ho v hr he
    subst v
    have ho' := hmem w ho
    have hr' := (hrmem w hr).1
    omega

/-- On `sharedRegister s r q a j` with `a < 2 ^ s` and `x_val < 2 ^ s`,
`patternMatches (sharedOuterSystem s r q) x_val` is `true` iff `a = x_val`. -/
theorem patternMatches_sharedOuterSystem_sharedRegister
    (s r q a x_val j : ℕ) (ha : a < 2 ^ s) (hx : x_val < 2 ^ s) :
    patternMatches (sharedOuterSystem s r q) x_val (sharedRegister s r q a j) =
      decide (a = x_val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, patternMatches_iff, sharedOuterSystem_length]
  simpa only [sharedRegister_outerSystem] using bounded_bits_iff a x_val s ha hx

theorem sharedOuterFlag_not_mem_sharedOuterSystem (s r q : ℕ) :
    sharedOuterFlag s r q ∉ sharedOuterSystem s r q := by
  intro hm
  have h := (sharedOuterSystem_mem s r q _).mp hm
  dsimp [sharedOuterFlag] at h
  omega

theorem patternMatches_sharedOuterSystem_update_outerFlag
    (s r q x_val : ℕ) (x : Reg (sharedWidth s r q)) (b : Bool) :
    patternMatches (sharedOuterSystem s r q) x_val
      (Function.update x (sharedOuterFlag s r q) b) =
      patternMatches (sharedOuterSystem s r q) x_val x :=
  patternMatches_update_outside (sharedOuterSystem s r q) x_val
    (sharedOuterFlag s r q) (sharedOuterFlag_not_mem_sharedOuterSystem s r q) x b

theorem sharedRegister_reflectWork (s r q outer value : ℕ)
    (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedReflectWork s r q) :
    sharedRegister s r q outer value w = false := by
  have h := ((sharedSegment_mem _ w).mp hw).1
  exact sharedRegister_aux s r q outer value w (by unfold sharedPreparedCount at h; omega)

theorem sharedOuterFlag_not_mem_sharedReflectWork (s r q : ℕ) :
    sharedOuterFlag s r q ∉ sharedReflectWork s r q := by
  intro hm
  have h := ((sharedSegment_mem _ _).mp hm).2
  dsimp [sharedOuterFlag] at h
  omega

theorem sharedRegister_update_outerFlag_reflectWork
    (s r q outer value : ℕ) (b : Bool)
    (w : Fin (sharedWidth s r q)) (hw : w ∈ sharedReflectWork s r q) :
    Function.update (sharedRegister s r q outer value) (sharedOuterFlag s r q) b w = false := by
  have hne : w ≠ sharedOuterFlag s r q :=
    fun he => sharedOuterFlag_not_mem_sharedReflectWork s r q (he ▸ hw)
  rw [Function.update_of_ne hne]
  exact sharedRegister_reflectWork s r q outer value w hw

theorem patternUpdate_sharedOuterSystem_sharedRegister
    (s r q a x_val j : ℕ) (ha : a < 2 ^ s) (hx : x_val < 2 ^ s) :
    patternUpdate (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedRegister s r q a j) =
      Function.update (sharedRegister s r q a j) (sharedOuterFlag s r q) (decide (a = x_val)) := by
  unfold patternUpdate
  rw [sharedRegister_outerFlag_false,
    patternMatches_sharedOuterSystem_sharedRegister s r q a x_val j ha hx,
    Bool.false_xor]

theorem patternUpdate_sharedOuterSystem_sharedRegister_true
    (s r q a x_val j : ℕ) (ha : a < 2 ^ s) (hx : x_val < 2 ^ s) (hax : a = x_val) :
    patternUpdate (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (Function.update (sharedRegister s r q a j) (sharedOuterFlag s r q) true) =
      sharedRegister s r q a j := by
  unfold patternUpdate
  rw [Function.update_self,
    patternMatches_sharedOuterSystem_update_outerFlag,
    patternMatches_sharedOuterSystem_sharedRegister s r q a x_val j ha hx,
    decide_eq_true hax, Bool.xor_self, Function.update_idem]
  rw [← sharedRegister_outerFlag_false s r q a j, Function.update_eq_self]

/-! ## Part 2: Single-State-Selected Block Word, Ideal Matrix, and Basis Action -/

/-- Paid gate word that tests `sharedOuterSystem s r q == x_val` into `sharedOuterFlag s r q`,
executes `sharedOuterReflectionSeqWord s r q vs`, and uncomputes `sharedOuterFlag s r q`. -/
def sharedStateSelectedBlockWord (s r q x_val : ℕ) (vs : List (List ℚ)) :
    List FiniteGateCode :=
  patternCode (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) ++
    sharedOuterReflectionSeqWord s r q vs ++
    patternCode (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q)

/-- Total elementary gate bill of `sharedStateSelectedBlockWord s r q x_val vs`. -/
def sharedStateSelectedBlockBill (s r q x_val : ℕ) (vs : List (List ℚ)) : ℕ :=
  2 * patternCost (sharedOuterSystem s r q) x_val + sharedOuterReflectionSeqBill s r q vs

/-- Ideal reference matrix for `sharedStateSelectedBlockWord`: conjugates
`sharedFlagControlledReflectionSeqMatrix s r q vs` by `patternMatrix`. -/
noncomputable def sharedStateSelectedBlockIdealMatrix (s r q x_val : ℕ) (vs : List (List ℚ)) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) *
    sharedFlagControlledReflectionSeqMatrix s r q vs *
    patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q)

theorem sharedStateSelectedBlockWord_matrix (s r q x_val : ℕ) (vs : List (List ℚ)) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) =
      patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) *
        finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs) *
        patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) := by
  simp only [sharedStateSelectedBlockWord, finiteWordMatrix_append, patternMatrix, Matrix.mul_assoc]

theorem sharedStateSelectedBlock_legal (s r q x_val : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ)) :
    finiteWordLegal (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) = true := by
  have hp : finiteWordLegal (sharedWidth s r q)
      (patternCode (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q)) = true :=
    patternCode_legal _ _ _ _ (sharedOuterSystem_pattern_nodup s r q) (by simp [hs])
  have hseq := sharedOuterReflectionSeq_legal s r q vs
  simp only [sharedStateSelectedBlockWord, finiteWordLegal, List.all_append,
    Bool.and_eq_true] at hp hseq ⊢
  exact ⟨⟨hp, hseq⟩, hp⟩

theorem sharedStateSelectedBlock_unitary (s r q x_val : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ)) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
  (finite_code_word_determinant_invariant _ _
    (sharedStateSelectedBlock_legal s r q x_val hs vs)).1

theorem sharedStateSelectedBlockIdealMatrix_unitary (s r q x_val : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    sharedStateSelectedBlockIdealMatrix s r q x_val vs ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  have hp := patternMatrix_unitary (sharedOuterFlag s r q) (sharedOuterSystem s r q)
    x_val (sharedReflectWork s r q) (sharedOuterSystem_pattern_nodup s r q) (by simp [hs])
  have hseq := sharedFlagControlledReflectionSeq_unitary s r q vs hvs
  exact (Matrix.unitaryGroup _ ℂ).mul_mem ((Matrix.unitaryGroup _ ℂ).mul_mem hp hseq) hp

theorem sharedStateSelectedBlock_queryCount (s r q x_val : ℕ) (vs : List (List ℚ)) :
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedStateSelectedBlockWord s r q x_val vs)) = 0 :=
  (finiteCodeCircuit_counts _ _).1

theorem sharedStateSelectedBlockWord_length (s r q x_val : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ)) :
    (sharedStateSelectedBlockWord s r q x_val vs).length =
      sharedStateSelectedBlockBill s r q x_val vs := by
  have hp := patternCode_length (sharedOuterFlag s r q) (sharedOuterSystem s r q)
    x_val (sharedReflectWork s r q) (by simp [hs])
  have hseq := sharedOuterReflectionSeqWord_length s r q vs
  simp only [sharedStateSelectedBlockWord, sharedStateSelectedBlockBill,
    List.length_append, hp, hseq, patternCost]
  omega

theorem sharedStateSelectedBlockBill_eq (s r q x_val : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ)) :
    GateCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedStateSelectedBlockWord s r q x_val vs)) =
      sharedStateSelectedBlockBill s r q x_val vs := by
  rw [(finiteCodeCircuit_counts _ _).2, sharedStateSelectedBlockWord_length s r q x_val hs vs]

theorem sharedStateSelectedBlockBill_le (s r q x_val : ℕ)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r) :
    sharedStateSelectedBlockBill s r q x_val vs ≤
      2 * (32 * s + 1) + vs.length * sharedOuterReflectionMaxBill r q := by
  have hp : patternCost (sharedOuterSystem s r q) x_val ≤ 32 * s + 1 := by
    simpa only [sharedOuterSystem_length] using patternCost_le (sharedOuterSystem s r q) x_val
  have hseq := sharedOuterReflectionSeqBill_le s r q vs hvs
  unfold sharedStateSelectedBlockBill
  omega

private theorem applyGate_sum {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} (M : Matrix I I ℂ) (s : Finset α) (f : α → Qatlib.Foundations.PureStateMath.QState I) :
    ApplyGate M (∑ x ∈ s, f x) = ∑ x ∈ s, ApplyGate M (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [ApplyGate]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, reflectionApplyGate_add, ih, Finset.sum_insert ha]

/-- Exact column action of `sharedStateSelectedBlockIdealMatrix` on clean basis states
`Ket (sharedRegister s r q o.val j₀.val)` (with `sharedOuterFlag = false`):
if `o.val = x_val`, it prepares the `emittedProduct` superposition on
`sharedRegister s r q o.val j.val` (with `sharedOuterFlag` restored to `false`);
if `o.val ≠ x_val`, it acts as the identity! -/
theorem sharedStateSelectedBlockIdealMatrix_column_endpoint
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (x_val : ℕ) (hx : x_val < 2 ^ s)
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)) :
    ApplyGate
      (sharedStateSelectedBlockIdealMatrix s r q x_val (rationalBlockDirections r dirs))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      if o.val = x_val then
        ∑ j : Fin (2 ^ r),
          ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
      else
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  have hd := sharedOuterSystem_pattern_nodup s r q
  have hw : (sharedOuterSystem s r q).length - 1 ≤ (sharedReflectWork s r q).length := by
    simpa only [sharedOuterSystem_length, sharedReflectWork_length] using hs
  rw [sharedStateSelectedBlockIdealMatrix, applyGate_mul, applyGate_mul,
    patternMatrix_action (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) hd hw (sharedRegister s r q o.val j₀.val)
      (sharedRegister_reflectWork s r q o.val j₀.val),
    patternUpdate_sharedOuterSystem_sharedRegister s r q o.val x_val j₀.val o.isLt hx]
  by_cases hox : o.val = x_val
  · rw [if_pos hox, decide_eq_true hox,
      sharedFlagControlledReflectionSeq_rationalBlockDirections_basis_true
        s r q dirs hdirs o j₀,
      applyGate_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [reflectionApplyGate_smul,
      patternMatrix_action (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q) hd hw _
        (sharedRegister_update_outerFlag_reflectWork s r q o.val j.val true),
      patternUpdate_sharedOuterSystem_sharedRegister_true s r q o.val x_val j.val
        o.isLt hx hox]
  · rw [if_neg hox, decide_eq_false hox,
      sharedFlagControlledReflectionSeq_basis_false s r q
        (rationalBlockDirections r dirs) o j₀]
    have hfalse :
        Function.update (sharedRegister s r q o.val j₀.val) (sharedOuterFlag s r q) false =
          sharedRegister s r q o.val j₀.val := by
      rw [← sharedRegister_outerFlag_false s r q o.val j₀.val, Function.update_eq_self]
    rw [hfalse,
      patternMatrix_action (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q) hd hw (sharedRegister s r q o.val j₀.val)
        (sharedRegister_reflectWork s r q o.val j₀.val),
      patternUpdate_sharedOuterSystem_sharedRegister s r q o.val x_val j₀.val o.isLt hx,
      decide_eq_false hox, hfalse]

/-- Non-interference across distinct outer states: any state-selected ideal block
for `y_val ≠ o.val` fixes every system-register superposition in the `o` outer-state sector. -/
theorem sharedStateSelectedBlockIdealMatrix_superposition_inactive
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (y_val : ℕ) (hy : y_val < 2 ^ s)
    (o : Fin (2 ^ s)) (hoy : o.val ≠ y_val)
    (c : Fin (2 ^ r) → ℂ) :
    ApplyGate
      (sharedStateSelectedBlockIdealMatrix s r q y_val (rationalBlockDirections r dirs))
      (∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) =
      ∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
  rw [applyGate_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflectionApplyGate_smul,
    sharedStateSelectedBlockIdealMatrix_column_endpoint hs dirs hdirs y_val hy o j,
    if_neg hoy]

/-! ## Part 3: Clean-Frame Operator-Norm Error & Resource Bounds -/

/-- Isometric column embedding `a ↦ (a, patternMatches (sharedOuterSystem s r q) x_val a.val)`
satisfying `patternMatrix ... * sharedFreshColumns s r q = sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val`. -/
noncomputable def sharedOuterPatternEmbed (s r q x_val : ℕ) :
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool)
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ :=
  fun qb a =>
    if qb.1 = a ∧ qb.2 = patternMatches (sharedOuterSystem s r q) x_val a.val then 1 else 0

theorem sharedOuterPatternEmbed_eq_ket (s r q x_val : ℕ)
    (qb : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q) × Bool)
    (a : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) :
    sharedOuterPatternEmbed s r q x_val qb a =
      Qatlib.Foundations.PureStateMath.Ket (a, patternMatches (sharedOuterSystem s r q) x_val a.val) qb := by
  simp [sharedOuterPatternEmbed, Qatlib.Foundations.PureStateMath.Ket, Prod.ext_iff]

theorem sharedOuterPatternEmbed_isometry (s r q x_val : ℕ) :
    (sharedOuterPatternEmbed s r q x_val)ᴴ * sharedOuterPatternEmbed s r q x_val = 1 := by
  ext a₁ a₂
  have heq :
      ((sharedOuterPatternEmbed s r q x_val)ᴴ * sharedOuterPatternEmbed s r q x_val) a₁ a₂ =
        Qatlib.Foundations.PureStateMath.Inner
          (Qatlib.Foundations.PureStateMath.Ket (a₁, patternMatches (sharedOuterSystem s r q) x_val a₁.val))
          (Qatlib.Foundations.PureStateMath.Ket (a₂, patternMatches (sharedOuterSystem s r q) x_val a₂.val)) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sharedOuterPatternEmbed_eq_ket,
      Qatlib.Foundations.PureStateMath.Inner, dotProduct]
  rw [heq, inner_ket_ket]
  by_cases h : a₁ = a₂
  · subst h; simp
  · simp [h]

theorem patternMatrix_mul_sharedFreshColumns (s r q x_val : ℕ)
    (hs : s - 1 ≤ sharedReflectWorkCount r q) :
    patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val (sharedReflectWork s r q) *
      sharedFreshColumns s r q =
    sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val := by
  ext y a
  have hd := sharedOuterSystem_pattern_nodup s r q
  have hw : (sharedOuterSystem s r q).length - 1 ≤ (sharedReflectWork s r q).length := by
    simpa only [sharedOuterSystem_length, sharedReflectWork_length] using hs
  have ha_work : ∀ w ∈ sharedReflectWork s r q, a.val w = false :=
    fun w hmem => a.property.2 w (List.mem_append_left _ hmem)
  have ha_outer : a.val (sharedOuterFlag s r q) = false :=
    a.property.2 (sharedOuterFlag s r q) (by simp [sharedFreshWork])
  have hlhs :
      (patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q) * sharedFreshColumns s r q) y a =
        Qatlib.Foundations.PureStateMath.Ket
          (Function.update a.val (sharedOuterFlag s r q)
            (patternMatches (sharedOuterSystem s r q) x_val a.val)) y := by
    rw [sharedFreshColumns_mul]
    change patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) y a.val = _
    rw [patternMatrix_columns (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) hd hw a.val y ha_work]
    simp [patternUpdate, ha_outer]
  have hrhs :
      (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val) y a =
        Qatlib.Foundations.PureStateMath.Ket
          (Function.update a.val (sharedOuterFlag s r q)
            (patternMatches (sharedOuterSystem s r q) x_val a.val)) y := by
    simp only [Matrix.mul_apply, sharedOuterPatternEmbed_eq_ket, Qatlib.Foundations.PureStateMath.Ket,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sharedFlagFrame_entry s r q y a
      (patternMatches (sharedOuterSystem s r q) x_val a.val)
  rw [hlhs, hrhs]

/-- Full physical/reference L2 operator-norm error of `sharedStateSelectedBlockWord`
on `sharedFreshColumns s r q`. -/
theorem sharedStateSelectedBlock_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q x_val : ℕ) (hq : 0 < q) (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) -
        sharedStateSelectedBlockIdealMatrix s r q x_val vs) *
          sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      (vs.length : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) := by
  let P := patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
    (sharedReflectWork s r q)
  let W_seq := finiteCodeWordMatrix (sharedWidth s r q) (sharedOuterReflectionSeqWord s r q vs)
  let U_seq := sharedFlagControlledReflectionSeqMatrix s r q vs
  let F := sharedFlagFrame s r q
  let E := sharedOuterPatternEmbed s r q x_val
  have hfactor :
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) -
        sharedStateSelectedBlockIdealMatrix s r q x_val vs) * sharedFreshColumns s r q =
        P * ((W_seq - U_seq) * F) * E := by
    calc (finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q x_val vs) -
            sharedStateSelectedBlockIdealMatrix s r q x_val vs) * sharedFreshColumns s r q
        = (P * W_seq * P - P * U_seq * P) * sharedFreshColumns s r q := by
          rw [sharedStateSelectedBlockWord_matrix, sharedStateSelectedBlockIdealMatrix]
      _ = P * (W_seq - U_seq) * (P * sharedFreshColumns s r q) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = P * (W_seq - U_seq) * (F * E) := by
          rw [patternMatrix_mul_sharedFreshColumns s r q x_val hs]
      _ = P * ((W_seq - U_seq) * F) * E := by
          simp only [Matrix.mul_assoc]
  have hk1 :
      (P * ((W_seq - U_seq) * F) * E) ⊗ₖ (1 : Matrix R R ℂ) =
        ((P * ((W_seq - U_seq) * F)) ⊗ₖ (1 : Matrix R R ℂ)) * (E ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul (P * ((W_seq - U_seq) * F)) E
        (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hk2 :
      (P * ((W_seq - U_seq) * F)) ⊗ₖ (1 : Matrix R R ℂ) =
        (P ⊗ₖ (1 : Matrix R R ℂ)) * (((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul] using
      Matrix.mul_kronecker_mul P ((W_seq - U_seq) * F)
        (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have hP_unit : P ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
    patternMatrix_unitary (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) (sharedOuterSystem_pattern_nodup s r q) (by simp; omega)
  have hP_iso : Pᴴ * P = 1 := Unitary.star_mul_self_of_mem hP_unit
  have hE_iso : Eᴴ * E = 1 := sharedOuterPatternEmbed_isometry s r q x_val
  have hP_norm : ‖P ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := sharedIsometry_reference_norm P hP_iso
  have hE_norm : ‖E ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := sharedIsometry_reference_norm E hE_iso
  rw [hfactor, hk1, hk2]
  have h1 :
      ‖((P ⊗ₖ (1 : Matrix R R ℂ)) * (((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ))) *
          (E ⊗ₖ (1 : Matrix R R ℂ))‖ ≤
        ‖(P ⊗ₖ (1 : Matrix R R ℂ)) * (((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ))‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE_norm)
  have h2 :
      ‖(P ⊗ₖ (1 : Matrix R R ℂ)) * (((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ))‖ ≤
        ‖((W_seq - U_seq) * F) ⊗ₖ (1 : Matrix R R ℂ)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP_norm)
  exact (h1.trans h2).trans (sharedFlagControlledReflectionSeq_error (R := R) s r q hq vs hvs)

/-! ## Part 4: Selector Precision & Complete State-Selected Compiled Block Endpoint -/

/-- Number of rotation slots in a worst-case `2 * n`-reflection shared block on `r` system bits. -/
def sharedBlockRotationSlots (n r : ℕ) : ℕ := (2 * n) * (2 ^ r - 1)

/-- Selector precision `q` guaranteeing that a `2 * n`-reflection shared block on `r` system bits
has physical/reference operator-norm error at most `1 / 2 ^ (k + 2)`. -/
def sharedBlockSelectorBits (n r k : ℕ) : ℕ :=
  (k + 2) + Nat.size (max 1 (sharedBlockRotationSlots n r)) + 6

theorem sharedBlockSelectorBits_pos (n r k : ℕ) :
    0 < sharedBlockSelectorBits n r k := by
  unfold sharedBlockSelectorBits
  omega

theorem sharedBlock_slot_error_budget (n r k q : ℕ)
    (hq : sharedBlockSelectorBits n r k ≤ q) :
    ((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) ≤
      1 / (2 : ℝ) ^ (k + 2) := by
  have hs : sharedBlockRotationSlots n r < 2 ^ Nat.size (max 1 (sharedBlockRotationSlots n r)) :=
    (Nat.le_max_right _ _).trans_lt (Nat.lt_size_self _)
  have hs' : (sharedBlockRotationSlots n r : ℝ) <
      (2 : ℝ) ^ Nat.size (max 1 (sharedBlockRotationSlots n r)) := by
    exact_mod_cast hs
  have hslots :
      ((2 * n : ℕ) : ℝ) * ((2 ^ r - 1 : ℕ) : ℝ) = (sharedBlockRotationSlots n r : ℝ) := by
    simp [sharedBlockRotationSlots, Nat.cast_mul]
  have hpow_le : (2 : ℝ) ^ sharedBlockSelectorBits n r k ≤ (2 : ℝ) ^ q :=
    pow_le_pow_right₀ (by norm_num) hq
  have hpow_eq : (2 : ℝ) ^ sharedBlockSelectorBits n r k =
      (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ Nat.size (max 1 (sharedBlockRotationSlots n r)) * 64 := by
    simp [sharedBlockSelectorBits, pow_add]
    ring
  have hrew :
      ((2 * n : ℕ) : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ)))) =
        (48 * (sharedBlockRotationSlots n r : ℝ)) / (2 : ℝ) ^ q := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hslots]
    ring
  rw [hrew]
  calc (48 * (sharedBlockRotationSlots n r : ℝ)) / (2 : ℝ) ^ q
      ≤ (48 * (sharedBlockRotationSlots n r : ℝ)) / (2 : ℝ) ^ sharedBlockSelectorBits n r k := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ ≤ (64 * (2 : ℝ) ^ Nat.size (max 1 (sharedBlockRotationSlots n r))) /
          ((2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ Nat.size (max 1 (sharedBlockRotationSlots n r)) * 64) := by
        rw [hpow_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.size (max 1 (sharedBlockRotationSlots n r)))]
    _ = 1 / (2 : ℝ) ^ (k + 2) := by field_simp

/-- Complete single-state-selected compiled block endpoint for `compileCheckedBlock T k x = some checked`:
legality, unitarity, zero queries, gate bound `≤ 2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q`,
physical/reference operator-norm error `≤ 1 / (2 : ℝ) ^ (k + 2)` on `sharedFreshColumns s r q`,
and exact conditional column action on `Ket (sharedRegister s r q o.val j₀.val)`. -/
theorem sharedStateSelectedCompiledBlock_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedBlockSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (x : Fin n) (hx : x.val < 2 ^ s)
    (checked : CheckedCompletion (2 ^ T.registerBits))
    (hchk : compileCheckedBlock T k x = some checked)
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ T.registerBits)) :
    let r := T.registerBits
    let dirs := checked.block.directions
    let vs := rationalBlockDirections r dirs
    let w := sharedStateSelectedBlockWord s r q x.val vs
    let U := sharedStateSelectedBlockIdealMatrix s r q x.val vs
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q ∧
    ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
    ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      if o.val = x.val then
        ∑ j : Fin (2 ^ r),
          ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)
      else
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  dsimp only
  obtain ⟨cx, hcx, _, _, _, _, _, hlen, hsafe, _, _⟩ :=
    compileCheckedBlock_endpoint S C P hC hP k T hT x
  have heq : checked = cx := Option.some.inj (hchk.symm.trans hcx)
  subst heq
  have hvalid := rationalBlockDirections_valid T.registerBits checked.block.directions hsafe
  have hs2 : s - 2 ≤ sharedReflectWorkCount T.registerBits q := by omega
  have hq_pos : 0 < q := (sharedBlockSelectorBits_pos n T.registerBits k).trans_le hq
  have hgate :
      GateCount (finiteCodeCircuit (sharedWidth s T.registerBits q)
        (sharedStateSelectedBlockWord s T.registerBits q x.val
          (rationalBlockDirections T.registerBits checked.block.directions))) ≤
        2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill T.registerBits q := by
    rw [sharedStateSelectedBlockBill_eq s T.registerBits q x.val hs2]
    refine (sharedStateSelectedBlockBill_le s T.registerBits q x.val _
      (fun v hv => (hvalid v hv).1)).trans ?_
    rw [rationalBlockDirections_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _
  have herr :
      ‖((finiteCodeWordMatrix (sharedWidth s T.registerBits q)
            (sharedStateSelectedBlockWord s T.registerBits q x.val
              (rationalBlockDirections T.registerBits checked.block.directions)) -
          sharedStateSelectedBlockIdealMatrix s T.registerBits q x.val
            (rationalBlockDirections T.registerBits checked.block.directions)) *
            sharedFreshColumns s T.registerBits q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2) := by
    have hlenR : (checked.block.directions.length : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast hlen
    refine (sharedStateSelectedBlock_error (R := R) s T.registerBits q x.val hq_pos hs _ hvalid).trans ?_
    rw [rationalBlockDirections_length]
    refine (mul_le_mul_of_nonneg_right hlenR (by positivity)).trans ?_
    exact sharedBlock_slot_error_budget n T.registerBits k q hq
  exact ⟨sharedStateSelectedBlock_legal s T.registerBits q x.val hs2 _,
    sharedStateSelectedBlock_unitary s T.registerBits q x.val hs2 _,
    sharedStateSelectedBlockIdealMatrix_unitary s T.registerBits q x.val hs2 _ hvalid,
    sharedStateSelectedBlock_queryCount s T.registerBits q x.val _,
    hgate,
    herr,
    sharedStateSelectedBlockIdealMatrix_column_endpoint hs
      checked.block.directions hsafe x.val hx o j₀⟩

/-- For fixed outer index `o : Fin (2 ^ s)`, the map sending `j : Fin (2 ^ r)` to
`sharedRegister s r q o.val j.val` is injective. -/
theorem sharedRegister_system_basis_injective (s r q : ℕ) (o : Fin (2 ^ s)) :
    Function.Injective (fun j : Fin (2 ^ r) => sharedRegister s r q o.val j.val) := by
  intro j₁ j₂ h
  exact ((sharedRegister_pair_eq s r q o o j₁ j₂).mp h).2.symm

/-- Cross-state Hilbert inner product on the state-selected outputs at a common outer
register `o : Fin (2 ^ s)`: equals the dot product of the `emittedProduct` columns. -/
theorem sharedStateSelectedBlockIdealMatrix_inner_endpoint
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (dirs_x dirs_y : List (Vector ℚ (2 ^ r)))
    (hdirs_x : ∀ d ∈ dirs_x, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2)
    (hdirs_y : ∀ d ∈ dirs_y, (1 / 2 : ℚ) ≤ ∑ i : Fin (2 ^ r), (d.get i) ^ 2)
    (o : Fin (2 ^ s)) (j₀ j₁ : Fin (2 ^ r)) :
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate
        (sharedStateSelectedBlockIdealMatrix s r q o.val (rationalBlockDirections r dirs_x))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)))
      (ApplyGate
        (sharedStateSelectedBlockIdealMatrix s r q o.val (rationalBlockDirections r dirs_y))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₁.val))) =
      ((∑ j : Fin (2 ^ r),
        emittedProduct dirs_x (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ *
          emittedProduct dirs_y (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₁ : ℝ) : ℂ) := by
  rw [sharedStateSelectedBlockIdealMatrix_column_endpoint hs dirs_x hdirs_x o.val o.isLt o j₀,
    sharedStateSelectedBlockIdealMatrix_column_endpoint hs dirs_y hdirs_y o.val o.isLt o j₁,
    if_pos rfl, if_pos rfl]
  exact inner_sum_real_ket_of_injective
    (fun j : Fin (2 ^ r) => sharedRegister s r q o.val j.val)
    (sharedRegister_system_basis_injective s r q o)
    (fun j => emittedProduct dirs_x 1 j j₀)
    (fun j => emittedProduct dirs_y 1 j j₁)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General (
  sharedOuterSystem
  sharedOuterSystem_length
  sharedOuterSystem_nodup
  sharedOuterSystem_mem
  sharedOuterSystem_getElem
  sharedRegister_outerSystem
  sharedOuterSystem_pattern_nodup
  patternMatches_sharedOuterSystem_sharedRegister
  sharedOuterFlag_not_mem_sharedOuterSystem
  patternMatches_sharedOuterSystem_update_outerFlag
  sharedRegister_reflectWork
  sharedOuterFlag_not_mem_sharedReflectWork
  sharedRegister_update_outerFlag_reflectWork
  patternUpdate_sharedOuterSystem_sharedRegister
  patternUpdate_sharedOuterSystem_sharedRegister_true
  sharedStateSelectedBlockWord
  sharedStateSelectedBlockBill
  sharedStateSelectedBlockIdealMatrix
  sharedStateSelectedBlockWord_matrix
  sharedStateSelectedBlock_legal
  sharedStateSelectedBlock_unitary
  sharedStateSelectedBlockIdealMatrix_unitary
  sharedStateSelectedBlock_queryCount
  sharedStateSelectedBlockWord_length
  sharedStateSelectedBlockBill_eq
  sharedStateSelectedBlockBill_le
  sharedStateSelectedBlockIdealMatrix_column_endpoint
  sharedStateSelectedBlockIdealMatrix_superposition_inactive
  sharedOuterPatternEmbed
  sharedOuterPatternEmbed_eq_ket
  sharedOuterPatternEmbed_isometry
  patternMatrix_mul_sharedFreshColumns
  sharedStateSelectedBlock_error
  sharedBlockRotationSlots
  sharedBlockSelectorBits
  sharedBlockSelectorBits_pos
  sharedBlock_slot_error_budget
  sharedStateSelectedCompiledBlock_endpoint
  sharedRegister_system_basis_injective
  sharedStateSelectedBlockIdealMatrix_inner_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

export QuantumAlgorithmResearch.CouplingCPCharacterization.General (
  sharedOuterSystem
  sharedOuterSystem_length
  sharedOuterSystem_nodup
  sharedOuterSystem_mem
  sharedOuterSystem_getElem
  sharedRegister_outerSystem
  sharedOuterSystem_pattern_nodup
  patternMatches_sharedOuterSystem_sharedRegister
  sharedOuterFlag_not_mem_sharedOuterSystem
  patternMatches_sharedOuterSystem_update_outerFlag
  sharedRegister_reflectWork
  sharedOuterFlag_not_mem_sharedReflectWork
  sharedRegister_update_outerFlag_reflectWork
  patternUpdate_sharedOuterSystem_sharedRegister
  patternUpdate_sharedOuterSystem_sharedRegister_true
  sharedStateSelectedBlockWord
  sharedStateSelectedBlockBill
  sharedStateSelectedBlockIdealMatrix
  sharedStateSelectedBlockWord_matrix
  sharedStateSelectedBlock_legal
  sharedStateSelectedBlock_unitary
  sharedStateSelectedBlockIdealMatrix_unitary
  sharedStateSelectedBlock_queryCount
  sharedStateSelectedBlockWord_length
  sharedStateSelectedBlockBill_eq
  sharedStateSelectedBlockBill_le
  sharedStateSelectedBlockIdealMatrix_column_endpoint
  sharedStateSelectedBlockIdealMatrix_superposition_inactive
  sharedOuterPatternEmbed
  sharedOuterPatternEmbed_eq_ket
  sharedOuterPatternEmbed_isometry
  patternMatrix_mul_sharedFreshColumns
  sharedStateSelectedBlock_error
  sharedBlockRotationSlots
  sharedBlockSelectorBits
  sharedBlockSelectorBits_pos
  sharedBlock_slot_error_budget
  sharedStateSelectedCompiledBlock_endpoint
  sharedRegister_system_basis_injective
  sharedStateSelectedBlockIdealMatrix_inner_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

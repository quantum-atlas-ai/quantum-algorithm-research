import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStateEndpoint
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Concatenated multi-state rational block bank and sector-by-sector Gram/orthogonality endpoint

This module concatenates the single-state-selected shared rational blocks
(`SharedRationalMultiStateEndpoint`) across an arbitrary list of outer states
to form a multi-state block bank on the shared physical register:

1. `sharedMultiStateBankWord`, `sharedMultiStateBankBill`, `sharedMultiStateBankIdealMatrix`,
   and `compiledMultiStateBankSpecs`:
   Sequential gate-word and right-to-left ideal unitary product for a bank of
   state-selected rational completion blocks, with legality, unitarity, zero queries,
   and uniform gate-bill bounds.
2. `sharedStateSelectedFrameMatrix`, `sharedStateSelectedBlockIdealMatrix_intertwine`,
   `sharedMultiStateBank_error_of_bound`, and `sharedMultiStateBank_error`:
   Every state-selected ideal block preserves the clean fresh reflection frame
   `sharedFreshColumns s r q` via an isometric reduced frame operator, yielding
   an additive L2 operator-norm hybrid error bound across the entire bank.
3. `sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne`,
   `sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne`,
   `sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup`, and
   `sharedCompiledMultiStateBank_endpoint`:
   For any `Nodup` list of outer states, the ideal bank acts as `emittedProduct` on each
   selected outer-state sector, acts as the identity on all unselected outer-state sectors,
   and preserves exact Hilbert orthogonality across distinct outer states for both the ideal
   and executed bank unitaries.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

/-! ## Part 1: Multi-State Bank Word, Bill, Ideal Matrix, and Resource Bounds -/

/-- Concatenated finite gate-code word for a bank of state-selected shared reflection blocks.
Under head-first execution semantics (`finiteWordMatrix_append`), the head block `p` of `p :: bs`
is executed first (rightmost matrix factor). -/
def sharedMultiStateBankWord (s r q : ℕ) (blocks : List (ℕ × List (List ℚ))) :
    List FiniteGateCode :=
  blocks.flatMap (fun p => sharedStateSelectedBlockWord s r q p.1 p.2)

@[simp] theorem sharedMultiStateBankWord_nil (s r q : ℕ) :
    sharedMultiStateBankWord s r q [] = [] := rfl

@[simp] theorem sharedMultiStateBankWord_cons (s r q : ℕ)
    (p : ℕ × List (List ℚ)) (bs : List (ℕ × List (List ℚ))) :
    sharedMultiStateBankWord s r q (p :: bs) =
      sharedStateSelectedBlockWord s r q p.1 p.2 ++ sharedMultiStateBankWord s r q bs := rfl

theorem sharedMultiStateBankWord_append (s r q : ℕ)
    (as bs : List (ℕ × List (List ℚ))) :
    sharedMultiStateBankWord s r q (as ++ bs) =
      sharedMultiStateBankWord s r q as ++ sharedMultiStateBankWord s r q bs := by
  simp [sharedMultiStateBankWord, List.flatMap_append]

/-- Total elementary gate bill of `sharedMultiStateBankWord s r q blocks`. -/
def sharedMultiStateBankBill (s r q : ℕ) (blocks : List (ℕ × List (List ℚ))) : ℕ :=
  (blocks.map (fun p => sharedStateSelectedBlockBill s r q p.1 p.2)).sum

@[simp] theorem sharedMultiStateBankBill_nil (s r q : ℕ) :
    sharedMultiStateBankBill s r q [] = 0 := rfl

@[simp] theorem sharedMultiStateBankBill_cons (s r q : ℕ)
    (p : ℕ × List (List ℚ)) (bs : List (ℕ × List (List ℚ))) :
    sharedMultiStateBankBill s r q (p :: bs) =
      sharedStateSelectedBlockBill s r q p.1 p.2 + sharedMultiStateBankBill s r q bs := rfl

/-- Ideal reference matrix for `sharedMultiStateBankWord s r q blocks`, multiplying
right-to-left to match head-first execution semantics (`finiteWordMatrix_append`). -/
noncomputable def sharedMultiStateBankIdealMatrix (s r q : ℕ) :
    List (ℕ × List (List ℚ)) → Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ
  | [] => 1
  | p :: bs =>
    sharedMultiStateBankIdealMatrix s r q bs *
      sharedStateSelectedBlockIdealMatrix s r q p.1 p.2

@[simp] theorem sharedMultiStateBankIdealMatrix_nil (s r q : ℕ) :
    sharedMultiStateBankIdealMatrix s r q [] = 1 := rfl

@[simp] theorem sharedMultiStateBankIdealMatrix_cons (s r q : ℕ)
    (p : ℕ × List (List ℚ)) (bs : List (ℕ × List (List ℚ))) :
    sharedMultiStateBankIdealMatrix s r q (p :: bs) =
      sharedMultiStateBankIdealMatrix s r q bs *
        sharedStateSelectedBlockIdealMatrix s r q p.1 p.2 := rfl

theorem sharedMultiStateBankIdealMatrix_append (s r q : ℕ)
    (as bs : List (ℕ × List (List ℚ))) :
    sharedMultiStateBankIdealMatrix s r q (as ++ bs) =
      sharedMultiStateBankIdealMatrix s r q bs *
        sharedMultiStateBankIdealMatrix s r q as := by
  induction as with
  | nil => simp [sharedMultiStateBankIdealMatrix]
  | cons a as ih =>
    simp only [List.cons_append, sharedMultiStateBankIdealMatrix_cons, ih, Matrix.mul_assoc]

theorem finiteCodeWordMatrix_sharedMultiStateBankWord_cons (s r q : ℕ)
    (p : ℕ × List (List ℚ)) (bs : List (ℕ × List (List ℚ))) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q (p :: bs)) =
      finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs) *
        finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q p.1 p.2) := by
  simp [sharedMultiStateBankWord_cons, finiteWordMatrix_append]

/-- Convert a list of state indices `xs : List (Fin n)` and a family of checked completions
`checked : Fin n → CheckedCompletion (2 ^ r)` into `(x.val, rationalBlockDirections r ...)`
specifications consumed by `sharedMultiStateBankWord` and `sharedMultiStateBankIdealMatrix`. -/
def compiledMultiStateBankSpecs {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) (xs : List (Fin n)) :
    List (ℕ × List (List ℚ)) :=
  xs.map (fun x => (x.val, rationalBlockDirections r (checked x).block.directions))

@[simp] theorem compiledMultiStateBankSpecs_nil {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) :
    compiledMultiStateBankSpecs r checked [] = [] := rfl

@[simp] theorem compiledMultiStateBankSpecs_cons {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) (x : Fin n) (xs : List (Fin n)) :
    compiledMultiStateBankSpecs r checked (x :: xs) =
      (x.val, rationalBlockDirections r (checked x).block.directions) ::
        compiledMultiStateBankSpecs r checked xs := rfl

@[simp] theorem compiledMultiStateBankSpecs_length {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) (xs : List (Fin n)) :
    (compiledMultiStateBankSpecs r checked xs).length = xs.length := by
  simp [compiledMultiStateBankSpecs]

theorem compiledMultiStateBankSpecs_map_fst {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) (xs : List (Fin n)) :
    (compiledMultiStateBankSpecs r checked xs).map Prod.fst = xs.map Fin.val := by
  simp [compiledMultiStateBankSpecs, List.map_map]

theorem compiledMultiStateBankSpecs_nodup_fst {n : ℕ} (r : ℕ)
    (checked : Fin n → CheckedCompletion (2 ^ r)) (xs : List (Fin n))
    (hxs : xs.Nodup) :
    ((compiledMultiStateBankSpecs r checked xs).map Prod.fst).Nodup := by
  rw [compiledMultiStateBankSpecs_map_fst]
  exact hxs.map Fin.val_injective

theorem sharedMultiStateBankWord_legal (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (blocks : List (ℕ × List (List ℚ))) :
    finiteWordLegal (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) = true := by
  induction blocks with
  | nil => rfl
  | cons p bs ih =>
    simpa only [sharedMultiStateBankWord_cons, finiteWordLegal, List.all_append,
      Bool.and_eq_true] using
      And.intro (sharedStateSelectedBlock_legal s r q p.1 hs p.2) ih

theorem sharedMultiStateBankWord_unitary (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (blocks : List (ℕ × List (List ℚ))) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ :=
  (finite_code_word_determinant_invariant _ _
    (sharedMultiStateBankWord_legal s r q hs blocks)).1

theorem sharedMultiStateBankIdealMatrix_unitary (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (blocks : List (ℕ × List (List ℚ)))
    (hblocks : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    sharedMultiStateBankIdealMatrix s r q blocks ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ := by
  induction blocks with
  | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | cons p bs ih =>
    have hp := hblocks p (by simp)
    have htail : ∀ q' ∈ bs, ∀ v ∈ q'.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0 :=
      fun q' hq' => hblocks q' (by simp [hq'])
    exact (Matrix.unitaryGroup _ ℂ).mul_mem (ih htail)
      (sharedStateSelectedBlockIdealMatrix_unitary s r q p.1 hs p.2 hp)

theorem sharedMultiStateBankWord_queries (s r q : ℕ)
    (blocks : List (ℕ × List (List ℚ))) :
    QueryCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedMultiStateBankWord s r q blocks)) = 0 :=
  (finiteCodeCircuit_counts _ _).1

theorem sharedMultiStateBankWord_length (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (blocks : List (ℕ × List (List ℚ))) :
    (sharedMultiStateBankWord s r q blocks).length =
      sharedMultiStateBankBill s r q blocks := by
  induction blocks with
  | nil => rfl
  | cons p bs ih =>
    simp only [sharedMultiStateBankWord_cons, List.length_append,
      sharedMultiStateBankBill_cons,
      sharedStateSelectedBlockWord_length s r q p.1 hs p.2, ih]

theorem sharedMultiStateBankBill_eq (s r q : ℕ)
    (hs : s - 2 ≤ sharedReflectWorkCount r q) (blocks : List (ℕ × List (List ℚ))) :
    GateCount (finiteCodeCircuit (sharedWidth s r q)
      (sharedMultiStateBankWord s r q blocks)) =
      sharedMultiStateBankBill s r q blocks := by
  rw [(finiteCodeCircuit_counts _ _).2, sharedMultiStateBankWord_length s r q hs blocks]

theorem sharedMultiStateBankWord_bill_le (s r q m : ℕ)
    (blocks : List (ℕ × List (List ℚ)))
    (hlen : ∀ p ∈ blocks, p.2.length ≤ m)
    (hvs : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r) :
    sharedMultiStateBankBill s r q blocks ≤
      blocks.length * (2 * (32 * s + 1) + m * sharedOuterReflectionMaxBill r q) := by
  induction blocks with
  | nil => simp
  | cons p bs ih =>
    have hp_bill := sharedStateSelectedBlockBill_le s r q p.1 p.2 (hvs p (by simp))
    have hp_len : p.2.length * sharedOuterReflectionMaxBill r q ≤
        m * sharedOuterReflectionMaxBill r q :=
      Nat.mul_le_mul_right _ (hlen p (by simp))
    have htail := ih (fun q' hq' => hlen q' (by simp [hq']))
      (fun q' hq' => hvs q' (by simp [hq']))
    simp only [sharedMultiStateBankBill_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## Part 2: Clean-Frame Intertwining & Hybrid Error Bound Across the Bank -/

theorem sharedDirectionMatrix_outer_testBit (s r q : ℕ) (v : List ℚ)
    (y : Reg (sharedWidth s r q)) (a : Fin (2 ^ s))
    (hy : sharedDirectionMatrix s r q v y a ≠ 0)
    (w : Fin (sharedWidth s r q)) (hw : w.val < s) :
    y w = a.val.testBit w.val := by
  have hex : ∃ j ∈ Finset.range (2 ^ r), y = sharedRegister s r q a.val j := by
    by_contra hall
    push Not at hall
    apply hy
    unfold sharedDirectionMatrix
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hne := hall j hj
    simp [Qatlib.Foundations.PureStateMath.Ket, hne]
  obtain ⟨j, _, rfl⟩ := hex
  exact sharedRegister_outer s r q a.val j w hw

theorem sharedDirectionReflection_preserves_outer_wire (s r q : ℕ) (v : List ℚ)
    (w : Fin (sharedWidth s r q)) (hw : w.val < s) :
    PreservesBit w (sharedDirectionReflectionMatrix s r q v) := by
  intro x y hxy
  have hne : y ≠ x := fun h => hxy (congrFun h w)
  have hprod : (sharedDirectionMatrix s r q v * (sharedDirectionMatrix s r q v)ᴴ) y x = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hya : sharedDirectionMatrix s r q v y a = 0
    · simp [hya]
    · by_cases hxa : sharedDirectionMatrix s r q v x a = 0
      · simp [hxa]
      · exfalso
        have hyw := sharedDirectionMatrix_outer_testBit s r q v y a hya w hw
        have hxw := sharedDirectionMatrix_outer_testBit s r q v x a hxa w hw
        exact hxy (hyw.trans hxw.symm)
  simp [sharedDirectionReflectionMatrix, hne, hprod]

theorem sharedDirectionReflection_preserves_patternMatches_outerSystem
    (s r q x_val : ℕ) (v : List ℚ) (y x : Reg (sharedWidth s r q))
    (h : sharedDirectionReflectionMatrix s r q v y x ≠ 0) :
    patternMatches (sharedOuterSystem s r q) x_val y =
      patternMatches (sharedOuterSystem s r q) x_val x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches_iff, sharedOuterSystem_length]
  have heq (i : ℕ) (hi : i < s) :
      y ((sharedOuterSystem s r q)[i]'(by simp [hi])) =
        x ((sharedOuterSystem s r q)[i]'(by simp [hi])) := by
    have hlt : ((sharedOuterSystem s r q)[i]'(by simp [hi])).val < s := by
      rw [sharedOuterSystem_getElem]
      exact hi
    by_contra hne
    exact h (sharedDirectionReflection_preserves_outer_wire s r q v _ hlt x y hne)
  constructor <;> intro hm i hi
  · rw [← heq i hi]; exact hm i hi
  · rw [heq i hi]; exact hm i hi

/-- Reduced clean-frame operator on `WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)`
induced by a single reflection `v` under outer pattern test `x_val`. -/
noncomputable def sharedStateSelectedFrameMatrix (s r q x_val : ℕ) (v : List ℚ) :
    Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))
      (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ :=
  fun a' a =>
    if patternMatches (sharedOuterSystem s r q) x_val a.val then
      workMatrix (sharedReflectFlag s r q) (sharedFreshWork s r q)
        (sharedDirectionReflectionMatrix s r q v) a' a
    else
      (1 : Matrix _ _ ℂ) a' a

theorem sharedFlagControlledFrameMatrix_mul_embed
    (s r q x_val : ℕ) (v : List ℚ) :
    sharedFlagControlledFrameMatrix s r q v * sharedOuterPatternEmbed s r q x_val =
      sharedOuterPatternEmbed s r q x_val * sharedStateSelectedFrameMatrix s r q x_val v := by
  ext ⟨a', b'⟩ a
  have hlhs :
      (sharedFlagControlledFrameMatrix s r q v * sharedOuterPatternEmbed s r q x_val) (a', b') a =
        sharedFlagControlledFrameMatrix s r q v (a', b')
          (a, patternMatches (sharedOuterSystem s r q) x_val a.val) := by
    simp only [Matrix.mul_apply, sharedOuterPatternEmbed_eq_ket, Qatlib.Foundations.PureStateMath.Ket,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm (a'' : WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) :
      sharedOuterPatternEmbed s r q x_val (a', b') a'' *
          sharedStateSelectedFrameMatrix s r q x_val v a'' a =
        if a'' = a' then
          (if b' = patternMatches (sharedOuterSystem s r q) x_val a'.val then 1 else 0) *
            sharedStateSelectedFrameMatrix s r q x_val v a' a
        else 0 := by
    by_cases ha'' : a'' = a'
    · subst ha''
      simp [sharedOuterPatternEmbed]
    · have hne : a' ≠ a'' := Ne.symm ha''
      simp [sharedOuterPatternEmbed, ha'', hne]
  have hrhs :
      (sharedOuterPatternEmbed s r q x_val * sharedStateSelectedFrameMatrix s r q x_val v) (a', b') a =
        (if b' = patternMatches (sharedOuterSystem s r q) x_val a'.val then 1 else 0) *
          sharedStateSelectedFrameMatrix s r q x_val v a' a := by
    rw [Matrix.mul_apply]
    simp_rw [hterm]
    simp
  rw [hlhs, hrhs]
  dsimp only [sharedFlagControlledFrameMatrix, sharedStateSelectedFrameMatrix]
  cases hm : patternMatches (sharedOuterSystem s r q) x_val a.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a' = a
    · subst ha
      simp [hm]
    · simp [ha]
  · simp only [↓reduceIte, Matrix.kroneckerMap_apply, Matrix.one_apply, workMatrix,
      Matrix.toBlock_apply]
    by_cases hmat : sharedDirectionReflectionMatrix s r q v a'.val a.val = 0
    · simp [hmat]
    · have hm' : patternMatches (sharedOuterSystem s r q) x_val a'.val = true := by
        rw [sharedDirectionReflection_preserves_patternMatches_outerSystem s r q x_val v a'.val a.val hmat]
        exact hm
      rw [hm']
      ring

/-- Reduced clean-frame operator on `WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)`
induced by a sequence of reflections `vs` under outer pattern test `x_val`. -/
noncomputable def sharedStateSelectedSeqFrameMatrix (s r q x_val : ℕ) :
    List (List ℚ) →
      Matrix (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q))
        (WorkBasis (sharedReflectFlag s r q) (sharedFreshWork s r q)) ℂ
  | [] => 1
  | v :: vs =>
    sharedStateSelectedSeqFrameMatrix s r q x_val vs *
      sharedStateSelectedFrameMatrix s r q x_val v

@[simp] theorem sharedStateSelectedSeqFrameMatrix_nil (s r q x_val : ℕ) :
    sharedStateSelectedSeqFrameMatrix s r q x_val [] = 1 := rfl

@[simp] theorem sharedStateSelectedSeqFrameMatrix_cons (s r q x_val : ℕ)
    (v : List ℚ) (vs : List (List ℚ)) :
    sharedStateSelectedSeqFrameMatrix s r q x_val (v :: vs) =
      sharedStateSelectedSeqFrameMatrix s r q x_val vs *
        sharedStateSelectedFrameMatrix s r q x_val v := rfl

theorem sharedFlagControlledReflectionSeq_mul_flagFrame_embed
    (s r q x_val : ℕ) (vs : List (List ℚ)) :
    sharedFlagControlledReflectionSeqMatrix s r q vs *
      (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val) =
      (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val) *
        sharedStateSelectedSeqFrameMatrix s r q x_val vs := by
  induction vs with
  | nil => simp [sharedFlagControlledReflectionSeqMatrix, sharedStateSelectedSeqFrameMatrix]
  | cons v vs ih =>
    calc sharedFlagControlledReflectionSeqMatrix s r q (v :: vs) *
            (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val)
        = sharedFlagControlledReflectionSeqMatrix s r q vs *
            ((sharedFlagControlledReflectionMatrix s r q v * sharedFlagFrame s r q) *
              sharedOuterPatternEmbed s r q x_val) := by
          simp only [sharedFlagControlledReflectionSeqMatrix_cons, Matrix.mul_assoc]
      _ = sharedFlagControlledReflectionSeqMatrix s r q vs *
            (sharedFlagFrame s r q *
              (sharedFlagControlledFrameMatrix s r q v *
                sharedOuterPatternEmbed s r q x_val)) := by
          rw [sharedFlagControlledReflection_intertwine, Matrix.mul_assoc]
      _ = (sharedFlagControlledReflectionSeqMatrix s r q vs *
            (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val)) *
            sharedStateSelectedFrameMatrix s r q x_val v := by
          rw [sharedFlagControlledFrameMatrix_mul_embed, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val) *
            sharedStateSelectedSeqFrameMatrix s r q x_val (v :: vs) := by
          rw [ih, sharedStateSelectedSeqFrameMatrix_cons, Matrix.mul_assoc]

theorem patternMatrix_selfadjoint {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length) :
    (patternMatrix c cs value ws)ᴴ = patternMatrix c cs value ws :=
  patternCode_selfadjoint c cs value ws hd hw

theorem patternMatrix_mul_self {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length) :
    patternMatrix c cs value ws * patternMatrix c cs value ws = 1 := by
  have hu : (patternMatrix c cs value ws)ᴴ * patternMatrix c cs value ws = 1 :=
    Unitary.star_mul_self_of_mem (patternMatrix_unitary c cs value ws hd hw)
  rwa [patternMatrix_selfadjoint c cs value ws hd hw] at hu

/-- Exact clean-frame intertwining for a state-selected block ideal matrix:
`sharedStateSelectedBlockIdealMatrix s r q x_val vs` maps `sharedFreshColumns s r q`
to `sharedFreshColumns s r q * sharedStateSelectedSeqFrameMatrix s r q x_val vs`. -/
theorem sharedStateSelectedBlockIdealMatrix_intertwine
    (s r q x_val : ℕ) (hs : s - 1 ≤ sharedReflectWorkCount r q) (vs : List (List ℚ)) :
    sharedStateSelectedBlockIdealMatrix s r q x_val vs * sharedFreshColumns s r q =
      sharedFreshColumns s r q * sharedStateSelectedSeqFrameMatrix s r q x_val vs := by
  have hPP :
      patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q) *
      patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
        (sharedReflectWork s r q) = 1 :=
    patternMatrix_mul_self (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) (sharedOuterSystem_pattern_nodup s r q) (by simp; omega)
  calc sharedStateSelectedBlockIdealMatrix s r q x_val vs * sharedFreshColumns s r q
      = patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
          (sharedReflectWork s r q) *
        (sharedFlagControlledReflectionSeqMatrix s r q vs *
          (patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
            (sharedReflectWork s r q) * sharedFreshColumns s r q)) := by
        simp only [sharedStateSelectedBlockIdealMatrix, Matrix.mul_assoc]
    _ = patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
          (sharedReflectWork s r q) *
        (sharedFlagControlledReflectionSeqMatrix s r q vs *
          (sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val)) := by
        rw [patternMatrix_mul_sharedFreshColumns s r q x_val hs]
    _ = patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
          (sharedReflectWork s r q) *
        ((sharedFlagFrame s r q * sharedOuterPatternEmbed s r q x_val) *
          sharedStateSelectedSeqFrameMatrix s r q x_val vs) := by
        rw [sharedFlagControlledReflectionSeq_mul_flagFrame_embed]
    _ = ((patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
            (sharedReflectWork s r q) *
          patternMatrix (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
            (sharedReflectWork s r q)) * sharedFreshColumns s r q) *
          sharedStateSelectedSeqFrameMatrix s r q x_val vs := by
        rw [← patternMatrix_mul_sharedFreshColumns s r q x_val hs]
        simp only [Matrix.mul_assoc]
    _ = sharedFreshColumns s r q * sharedStateSelectedSeqFrameMatrix s r q x_val vs := by
        rw [hPP, Matrix.one_mul]

/-- The reduced clean-frame operator `sharedStateSelectedSeqFrameMatrix s r q x_val vs`
is an isometry whenever all directions in `vs` are valid. -/
theorem sharedStateSelectedSeqFrameMatrix_isometry
    (s r q x_val : ℕ) (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    (sharedStateSelectedSeqFrameMatrix s r q x_val vs)ᴴ *
      sharedStateSelectedSeqFrameMatrix s r q x_val vs = 1 := by
  let U := sharedStateSelectedBlockIdealMatrix s r q x_val vs
  let F := sharedFreshColumns s r q
  let B := sharedStateSelectedSeqFrameMatrix s r q x_val vs
  have hF : Fᴴ * F = 1 := sharedFreshColumns_isometry s r q
  have hU : Uᴴ * U = 1 :=
    Unitary.star_mul_self_of_mem
      (sharedStateSelectedBlockIdealMatrix_unitary s r q x_val (by omega) vs hvs)
  have hUF : U * F = F * B :=
    sharedStateSelectedBlockIdealMatrix_intertwine s r q x_val hs vs
  calc Bᴴ * B = Bᴴ * (Fᴴ * F) * B := by rw [hF, Matrix.mul_one]
    _ = (F * B)ᴴ * (F * B) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (U * F)ᴴ * (U * F) := by rw [hUF]
    _ = Fᴴ * (Uᴴ * U) * F := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, hF]

/-- Multi-block hybrid physical/reference L2 operator-norm error bound on `sharedFreshColumns s r q`
given a uniform per-block error bound `ε`. -/
theorem sharedMultiStateBank_error_of_bound
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q : ℕ) (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hblocks : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ p ∈ blocks,
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q p.1 p.2) -
          sharedStateSelectedBlockIdealMatrix s r q p.1 p.2) *
            sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ ε) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) -
        sharedMultiStateBankIdealMatrix s r q blocks) *
          sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      (blocks.length : ℝ) * ε := by
  let _ := hε
  induction blocks with
  | nil =>
    simp [sharedMultiStateBankWord, sharedMultiStateBankIdealMatrix, finiteCodeWordMatrix]
  | cons p bs ih =>
    have hp_valid := hblocks p (by simp)
    have htail_valid : ∀ q' ∈ bs, ∀ v ∈ q'.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0 :=
      fun q' hq' => hblocks q' (by simp [hq'])
    have hW_seq :
        (finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs))ᴴ *
          finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs) = 1 :=
      Unitary.star_mul_self_of_mem (sharedMultiStateBankWord_unitary s r q (by omega) bs)
    have hB_step := sharedStateSelectedSeqFrameMatrix_isometry s r q p.1 hs p.2 hp_valid
    have hinter := sharedStateSelectedBlockIdealMatrix_intertwine s r q p.1 hs p.2
    have hstep := sharedFlagFrame_hybrid_step (R := R)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs))
      (sharedMultiStateBankIdealMatrix s r q bs)
      (finiteCodeWordMatrix (sharedWidth s r q) (sharedStateSelectedBlockWord s r q p.1 p.2))
      (sharedStateSelectedBlockIdealMatrix s r q p.1 p.2)
      (sharedFreshColumns s r q)
      (sharedStateSelectedSeqFrameMatrix s r q p.1 p.2)
      hW_seq hB_step hinter
    have herr_p := herr p (by simp)
    have herr_bs := ih htail_valid (fun q' hq' => herr q' (by simp [hq']))
    simp only [finiteCodeWordMatrix_sharedMultiStateBankWord_cons,
      sharedMultiStateBankIdealMatrix_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs) *
            finiteCodeWordMatrix (sharedWidth s r q)
              (sharedStateSelectedBlockWord s r q p.1 p.2) -
            sharedMultiStateBankIdealMatrix s r q bs *
              sharedStateSelectedBlockIdealMatrix s r q p.1 p.2) *
              sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖
        ≤ ‖((finiteCodeWordMatrix (sharedWidth s r q)
              (sharedStateSelectedBlockWord s r q p.1 p.2) -
            sharedStateSelectedBlockIdealMatrix s r q p.1 p.2) *
              sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ +
          ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q bs) -
            sharedMultiStateBankIdealMatrix s r q bs) *
              sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ := hstep
      _ ≤ ε + (bs.length : ℝ) * ε := add_le_add herr_p herr_bs
      _ = ((bs.length : ℝ) + 1) * ε := by ring

/-- Multi-block physical/reference L2 operator-norm error bound when every block in `blocks`
has at most `m` reflections. -/
theorem sharedMultiStateBank_error
    {R : Type*} [Fintype R] [DecidableEq R]
    (s r q m : ℕ) (hq : 0 < q) (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hlen : ∀ p ∈ blocks, p.2.length ≤ m)
    (hblocks : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0) :
    ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) -
        sharedMultiStateBankIdealMatrix s r q blocks) *
          sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
      (blocks.length : ℝ) *
        ((m : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))) := by
  apply sharedMultiStateBank_error_of_bound s r q hs blocks hblocks
    ((m : ℝ) * (4 * (((2 ^ r - 1 : ℕ) : ℝ) * (12 / ((2 ^ q : ℕ) : ℝ))))) (by positivity)
  intro p hp
  have herr_p := sharedStateSelectedBlock_error (R := R) s r q p.1 hq hs p.2 (hblocks p hp)
  have hlenR : (p.2.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlen p hp
  exact herr_p.trans (mul_le_mul_of_nonneg_right hlenR (by positivity))

/-! ## Part 3: Sector-by-Sector Ideal Action & Orthogonality for `Nodup` Outer Indices -/

private theorem applyGate_sum {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} (M : Matrix I I ℂ) (s : Finset α) (f : α → Qatlib.Foundations.PureStateMath.QState I) :
    ApplyGate M (∑ x ∈ s, f x) = ∑ x ∈ s, ApplyGate M (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [ApplyGate]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, reflectionApplyGate_add, ih, Finset.sum_insert ha]

/-- Any state-selected ideal block `sharedStateSelectedBlockIdealMatrix s r q x_val vs`
(for arbitrary `vs : List (List ℚ)`) acts as the identity on `Ket (sharedRegister s r q o.val j₀.val)`
whenever `o.val ≠ x_val`. -/
theorem sharedStateSelectedBlockIdealMatrix_applyGate_of_ne
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (x_val : ℕ) (hx : x_val < 2 ^ s) (vs : List (List ℚ))
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)) (hox : o.val ≠ x_val) :
    ApplyGate
      (sharedStateSelectedBlockIdealMatrix s r q x_val vs)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  have hd := sharedOuterSystem_pattern_nodup s r q
  have hw : (sharedOuterSystem s r q).length - 1 ≤ (sharedReflectWork s r q).length := by
    simpa only [sharedOuterSystem_length, sharedReflectWork_length] using hs
  have hfalse :
      Function.update (sharedRegister s r q o.val j₀.val) (sharedOuterFlag s r q) false =
        sharedRegister s r q o.val j₀.val := by
    rw [← sharedRegister_outerFlag_false s r q o.val j₀.val, Function.update_eq_self]
  rw [sharedStateSelectedBlockIdealMatrix, applyGate_mul, applyGate_mul,
    patternMatrix_action (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) hd hw (sharedRegister s r q o.val j₀.val)
      (sharedRegister_reflectWork s r q o.val j₀.val),
    patternUpdate_sharedOuterSystem_sharedRegister s r q o.val x_val j₀.val o.isLt hx,
    decide_eq_false hox,
    sharedFlagControlledReflectionSeq_basis_false s r q vs o j₀,
    hfalse,
    patternMatrix_action (sharedOuterFlag s r q) (sharedOuterSystem s r q) x_val
      (sharedReflectWork s r q) hd hw (sharedRegister s r q o.val j₀.val)
      (sharedRegister_reflectWork s r q o.val j₀.val),
    patternUpdate_sharedOuterSystem_sharedRegister s r q o.val x_val j₀.val o.isLt hx,
    decide_eq_false hox, hfalse]

/-- Any state-selected ideal block `sharedStateSelectedBlockIdealMatrix s r q x_val vs`
fixes every system-register superposition in the `o` outer-state sector when `o.val ≠ x_val`. -/
theorem sharedStateSelectedBlockIdealMatrix_applyGate_superposition_of_ne
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (x_val : ℕ) (hx : x_val < 2 ^ s) (vs : List (List ℚ))
    (o : Fin (2 ^ s)) (hox : o.val ≠ x_val) (c : Fin (2 ^ r) → ℂ) :
    ApplyGate
      (sharedStateSelectedBlockIdealMatrix s r q x_val vs)
      (∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) =
      ∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
  rw [applyGate_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflectionApplyGate_smul,
    sharedStateSelectedBlockIdealMatrix_applyGate_of_ne hs x_val hx vs o j hox]

/-- If `o.val ≠ p.1` for every block `p ∈ blocks`, then `sharedMultiStateBankIdealMatrix s r q blocks`
fixes `Ket (sharedRegister s r q o.val j₀.val)`. -/
theorem sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hbounds : ∀ p ∈ blocks, p.1 < 2 ^ s)
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r))
    (hne : ∀ p ∈ blocks, o.val ≠ p.1) :
    ApplyGate
      (sharedMultiStateBankIdealMatrix s r q blocks)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
  induction blocks with
  | nil => simp [sharedMultiStateBankIdealMatrix, ApplyGate]
  | cons p bs ih =>
    rw [sharedMultiStateBankIdealMatrix_cons, applyGate_mul,
      sharedStateSelectedBlockIdealMatrix_applyGate_of_ne hs p.1
        (hbounds p (by simp)) p.2 o j₀ (hne p (by simp)),
      ih (fun q' hq' => hbounds q' (by simp [hq']))
        (fun q' hq' => hne q' (by simp [hq']))]

/-- If `o.val ≠ p.1` for every block `p ∈ blocks`, then `sharedMultiStateBankIdealMatrix s r q blocks`
fixes every system-register superposition in the `o` outer-state sector. -/
theorem sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hbounds : ∀ p ∈ blocks, p.1 < 2 ^ s)
    (o : Fin (2 ^ s)) (hne : ∀ p ∈ blocks, o.val ≠ p.1)
    (c : Fin (2 ^ r) → ℂ) :
    ApplyGate
      (sharedMultiStateBankIdealMatrix s r q blocks)
      (∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) =
      ∑ j : Fin (2 ^ r), c j • Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
  rw [applyGate_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [reflectionApplyGate_smul,
    sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne hs blocks hbounds o j hne]

/-- If `blocks` has `Nodup` outer indices and contains `(x_val, rationalBlockDirections r dirs)`,
then on `o.val = x_val`, `sharedMultiStateBankIdealMatrix s r q blocks` prepares the exact
`emittedProduct dirs 1` superposition in the `o` outer-state sector, with all preceding and
subsequent blocks acting as the identity on that sector. -/
theorem sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hnodup : (blocks.map Prod.fst).Nodup)
    (hbounds : ∀ p ∈ blocks, p.1 < 2 ^ s)
    (x_val : ℕ) (dirs : List (Vector ℚ (2 ^ r)))
    (hdirs : ∀ d ∈ dirs, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (hmem : (x_val, rationalBlockDirections r dirs) ∈ blocks)
    (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)) (hox : o.val = x_val) :
    ApplyGate
      (sharedMultiStateBankIdealMatrix s r q blocks)
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
      ∑ j : Fin (2 ^ r),
        ((emittedProduct dirs (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
  induction blocks with
  | nil => cases hmem
  | cons p bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_mem, hbs_nodup⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead
      have hx : x_val < 2 ^ s := hbounds (x_val, rationalBlockDirections r dirs) (by simp)
      have hne_bs : ∀ q' ∈ bs, o.val ≠ q'.1 := by
        intro q' hq' heq
        apply hp_not_mem
        rw [← hox, heq]
        exact List.mem_map.mpr ⟨q', hq', rfl⟩
      rw [sharedMultiStateBankIdealMatrix_cons, applyGate_mul,
        sharedStateSelectedBlockIdealMatrix_column_endpoint hs dirs hdirs x_val hx o j₀,
        if_pos hox,
        sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne hs bs
          (fun q' hq' => hbounds q' (by simp [hq'])) o hne_bs]
    · have hox_ne_p : o.val ≠ p.1 := by
        intro heq
        apply hp_not_mem
        rw [← heq, hox]
        exact List.mem_map.mpr ⟨(x_val, rationalBlockDirections r dirs), htail, rfl⟩
      rw [sharedMultiStateBankIdealMatrix_cons, applyGate_mul,
        sharedStateSelectedBlockIdealMatrix_applyGate_of_ne hs p.1
          (hbounds p (by simp)) p.2 o j₀ hox_ne_p,
        ih hbs_nodup (fun q' hq' => hbounds q' (by simp [hq'])) htail]

/-- Any unitary matrix preserves the Hilbert inner product `Inner`. -/
theorem inner_applyGate_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M ∈ Matrix.unitaryGroup I ℂ)
    (φ₁ φ₂ : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate M φ₁) (ApplyGate M φ₂) = Qatlib.Foundations.PureStateMath.Inner φ₁ φ₂ := by
  have hM_iso : Mᴴ * M = 1 := Unitary.star_mul_self_of_mem hM
  unfold Qatlib.Foundations.PureStateMath.Inner ApplyGate
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hM_iso, Matrix.vecMul_one]

/-- Basis kets in distinct outer-state sectors `o₁ ≠ o₂` are orthogonal. -/
theorem inner_sharedRegister_of_ne (s r q : ℕ)
    (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)) (hne : o₁ ≠ o₂) :
    Qatlib.Foundations.PureStateMath.Inner
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val)) = 0 := by
  rw [inner_ket_ket, if_neg]
  intro heq
  exact hne ((sharedRegister_pair_eq s r q o₁ o₂ j₁ j₂).mp heq).1.symm

/-- Both the ideal and executed multi-state bank unitaries preserve exact orthogonality
between states initialized in distinct outer-state sectors `o₁ ≠ o₂`. -/
theorem sharedMultiStateBank_orthogonal_of_ne
    (s r q : ℕ) (hs : s - 2 ≤ sharedReflectWorkCount r q)
    (blocks : List (ℕ × List (List ℚ)))
    (hblocks : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0)
    (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)) (hne : o₁ ≠ o₂) :
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
      (ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner
      (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
        (sharedMultiStateBankWord s r q blocks))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
      (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q)
        (sharedMultiStateBankWord s r q blocks))
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 := by
  have horth := inner_sharedRegister_of_ne s r q o₁ o₂ j₁ j₂ hne
  constructor
  · rw [inner_applyGate_unitary _
      (sharedMultiStateBankIdealMatrix_unitary s r q hs blocks hblocks), horth]
  · rw [inner_applyGate_unitary _
      (sharedMultiStateBankWord_unitary s r q hs blocks), horth]

/-! ## Part 4: End-to-End Compiled Multi-State Bank Endpoint -/

/-- Complete compiled multi-state bank endpoint for a `Nodup` list of states `xs : List (Fin n)`:
packages legality, unitarity of executed and ideal bank matrices, zero queries,
gate count `≤ xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)`,
clean-frame L2 operator-norm error `≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2))`,
identity action on unselected outer states, `emittedProduct` preparation on every selected
outer state `x ∈ xs`, and exact orthogonality across distinct outer states `o₁ ≠ o₂`. -/
theorem sharedCompiledMultiStateBank_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedBlockSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (xs : List (Fin n)) (hxs_nodup : xs.Nodup) (hxs_lt : ∀ x ∈ xs, x.val < 2 ^ s) :
    let r := T.registerBits
    let blocks := compiledMultiStateBankSpecs r checked xs
    let w := sharedMultiStateBankWord s r q blocks
    let U := sharedMultiStateBankIdealMatrix s r q blocks
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
    ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
      (∀ x ∈ xs, o.val ≠ x.val) →
      ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) ∧
    (∀ (x : Fin n), x ∈ xs → ∀ (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r)),
      o.val = x.val →
      ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
        ∑ j : Fin (2 ^ r),
          ((emittedProduct (checked x).block.directions
            (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val)) ∧
    (∀ (o₁ o₂ : Fin (2 ^ s)) (j₁ j₂ : Fin (2 ^ r)),
      o₁ ≠ o₂ →
      Qatlib.Foundations.PureStateMath.Inner
        (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
        (ApplyGate U (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0 ∧
      Qatlib.Foundations.PureStateMath.Inner
        (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₁.val j₁.val)))
        (ApplyGate (finiteCodeWordMatrix (sharedWidth s r q) w)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o₂.val j₂.val))) = 0) := by
  dsimp only
  let r := T.registerBits
  let blocks := compiledMultiStateBankSpecs r checked xs
  have hs2 : s - 2 ≤ sharedReflectWorkCount r q :=
    (Nat.sub_le_sub_left (by decide : 1 ≤ 2) s).trans hs
  have hq_pos : 0 < q := (sharedBlockSelectorBits_pos n r k).trans_le hq
  have hx_props (x : Fin n) :
      (checked x).block.directions.length ≤ 2 * n ∧
      ∀ d ∈ (checked x).block.directions, (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2 := by
    obtain ⟨cx, hcx, _, _, _, _, _, hlen, hsafe, _, _⟩ :=
      compileCheckedBlock_endpoint S C P hC hP k T hT x
    have heq : checked x = cx := Option.some.inj ((hchk x).symm.trans hcx)
    subst heq
    exact ⟨hlen, hsafe⟩
  have hblocks_valid : ∀ p ∈ blocks, ∀ v ∈ p.2, v.length ≤ 2 ^ r ∧ ∃ x ∈ v, x ≠ 0 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact rationalBlockDirections_valid r (checked x).block.directions (hx_props x).2
  have hblocks_len : ∀ p ∈ blocks, p.2.length ≤ 2 * n := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    simpa only [rationalBlockDirections_length] using (hx_props x).1
  have hblocks_bounds : ∀ p ∈ blocks, p.1 < 2 ^ s := by
    intro p hp
    obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hp
    exact hxs_lt x hx_mem
  have hgate :
      GateCount (finiteCodeCircuit (sharedWidth s r q)
        (sharedMultiStateBankWord s r q blocks)) ≤
        xs.length * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) := by
    rw [sharedMultiStateBankBill_eq s r q hs2 blocks]
    simpa only [blocks, compiledMultiStateBankSpecs_length] using
      sharedMultiStateBankWord_bill_le s r q (2 * n) blocks hblocks_len
        (fun p hp v hv => (hblocks_valid p hp v hv).1)
  have herr :
      ‖((finiteCodeWordMatrix (sharedWidth s r q) (sharedMultiStateBankWord s r q blocks) -
          sharedMultiStateBankIdealMatrix s r q blocks) * sharedFreshColumns s r q) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ (xs.length : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) := by
    have hbank := sharedMultiStateBank_error (R := R) s r q (2 * n) hq_pos hs blocks
      hblocks_len hblocks_valid
    rw [compiledMultiStateBankSpecs_length] at hbank
    refine hbank.trans ?_
    apply mul_le_mul_of_nonneg_left (sharedBlock_slot_error_budget n r k q hq) (by positivity)
  have hunselected (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r))
      (hne : ∀ x ∈ xs, o.val ≠ x.val) :
      ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val) := by
    apply sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne hs blocks hblocks_bounds o j₀
    intro p hp
    obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hp
    exact hne x hx_mem
  have hselected (x : Fin n) (hx_mem : x ∈ xs) (o : Fin (2 ^ s)) (j₀ : Fin (2 ^ r))
      (hox : o.val = x.val) :
      ApplyGate (sharedMultiStateBankIdealMatrix s r q blocks)
        (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j₀.val)) =
        ∑ j : Fin (2 ^ r),
          ((emittedProduct (checked x).block.directions
            (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j j₀ : ℝ) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q o.val j.val) := by
    have hmem : (x.val, rationalBlockDirections r (checked x).block.directions) ∈ blocks :=
      List.mem_map_of_mem hx_mem
    exact sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup hs blocks
      (compiledMultiStateBankSpecs_nodup_fst r checked xs hxs_nodup)
      hblocks_bounds x.val (checked x).block.directions (hx_props x).2 hmem o j₀ hox
  refine ⟨sharedMultiStateBankWord_legal s r q hs2 blocks,
    sharedMultiStateBankWord_unitary s r q hs2 blocks,
    sharedMultiStateBankIdealMatrix_unitary s r q hs2 blocks hblocks_valid,
    sharedMultiStateBankWord_queries s r q blocks,
    hgate,
    herr,
    hunselected,
    hselected,
    fun o₁ o₂ j₁ j₂ hne =>
      sharedMultiStateBank_orthogonal_of_ne s r q hs2 blocks hblocks_valid o₁ o₂ j₁ j₂ hne⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedMultiStateBankWord
  sharedMultiStateBankWord_nil
  sharedMultiStateBankWord_cons
  sharedMultiStateBankWord_append
  sharedMultiStateBankBill
  sharedMultiStateBankBill_nil
  sharedMultiStateBankBill_cons
  sharedMultiStateBankIdealMatrix
  sharedMultiStateBankIdealMatrix_nil
  sharedMultiStateBankIdealMatrix_cons
  sharedMultiStateBankIdealMatrix_append
  finiteCodeWordMatrix_sharedMultiStateBankWord_cons
  compiledMultiStateBankSpecs
  compiledMultiStateBankSpecs_nil
  compiledMultiStateBankSpecs_cons
  compiledMultiStateBankSpecs_length
  compiledMultiStateBankSpecs_map_fst
  compiledMultiStateBankSpecs_nodup_fst
  sharedMultiStateBankWord_legal
  sharedMultiStateBankWord_unitary
  sharedMultiStateBankIdealMatrix_unitary
  sharedMultiStateBankWord_queries
  sharedMultiStateBankWord_length
  sharedMultiStateBankBill_eq
  sharedMultiStateBankWord_bill_le
  sharedDirectionMatrix_outer_testBit
  sharedDirectionReflection_preserves_outer_wire
  sharedDirectionReflection_preserves_patternMatches_outerSystem
  sharedStateSelectedFrameMatrix
  sharedFlagControlledFrameMatrix_mul_embed
  sharedStateSelectedSeqFrameMatrix
  sharedStateSelectedSeqFrameMatrix_nil
  sharedStateSelectedSeqFrameMatrix_cons
  sharedFlagControlledReflectionSeq_mul_flagFrame_embed
  patternMatrix_selfadjoint
  patternMatrix_mul_self
  sharedStateSelectedBlockIdealMatrix_intertwine
  sharedStateSelectedSeqFrameMatrix_isometry
  sharedMultiStateBank_error_of_bound
  sharedMultiStateBank_error
  sharedStateSelectedBlockIdealMatrix_applyGate_of_ne
  sharedStateSelectedBlockIdealMatrix_applyGate_superposition_of_ne
  sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup
  inner_applyGate_unitary
  inner_sharedRegister_of_ne
  sharedMultiStateBank_orthogonal_of_ne
  sharedCompiledMultiStateBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedMultiStateBankWord
  sharedMultiStateBankWord_nil
  sharedMultiStateBankWord_cons
  sharedMultiStateBankWord_append
  sharedMultiStateBankBill
  sharedMultiStateBankBill_nil
  sharedMultiStateBankBill_cons
  sharedMultiStateBankIdealMatrix
  sharedMultiStateBankIdealMatrix_nil
  sharedMultiStateBankIdealMatrix_cons
  sharedMultiStateBankIdealMatrix_append
  finiteCodeWordMatrix_sharedMultiStateBankWord_cons
  compiledMultiStateBankSpecs
  compiledMultiStateBankSpecs_nil
  compiledMultiStateBankSpecs_cons
  compiledMultiStateBankSpecs_length
  compiledMultiStateBankSpecs_map_fst
  compiledMultiStateBankSpecs_nodup_fst
  sharedMultiStateBankWord_legal
  sharedMultiStateBankWord_unitary
  sharedMultiStateBankIdealMatrix_unitary
  sharedMultiStateBankWord_queries
  sharedMultiStateBankWord_length
  sharedMultiStateBankBill_eq
  sharedMultiStateBankWord_bill_le
  sharedDirectionMatrix_outer_testBit
  sharedDirectionReflection_preserves_outer_wire
  sharedDirectionReflection_preserves_patternMatches_outerSystem
  sharedStateSelectedFrameMatrix
  sharedFlagControlledFrameMatrix_mul_embed
  sharedStateSelectedSeqFrameMatrix
  sharedStateSelectedSeqFrameMatrix_nil
  sharedStateSelectedSeqFrameMatrix_cons
  sharedFlagControlledReflectionSeq_mul_flagFrame_embed
  patternMatrix_selfadjoint
  patternMatrix_mul_self
  sharedStateSelectedBlockIdealMatrix_intertwine
  sharedStateSelectedSeqFrameMatrix_isometry
  sharedMultiStateBank_error_of_bound
  sharedMultiStateBank_error
  sharedStateSelectedBlockIdealMatrix_applyGate_of_ne
  sharedStateSelectedBlockIdealMatrix_applyGate_superposition_of_ne
  sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup
  inner_applyGate_unitary
  inner_sharedRegister_of_ne
  sharedMultiStateBank_orthogonal_of_ne
  sharedCompiledMultiStateBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  sharedMultiStateBankWord
  sharedMultiStateBankWord_nil
  sharedMultiStateBankWord_cons
  sharedMultiStateBankWord_append
  sharedMultiStateBankBill
  sharedMultiStateBankBill_nil
  sharedMultiStateBankBill_cons
  sharedMultiStateBankIdealMatrix
  sharedMultiStateBankIdealMatrix_nil
  sharedMultiStateBankIdealMatrix_cons
  sharedMultiStateBankIdealMatrix_append
  finiteCodeWordMatrix_sharedMultiStateBankWord_cons
  compiledMultiStateBankSpecs
  compiledMultiStateBankSpecs_nil
  compiledMultiStateBankSpecs_cons
  compiledMultiStateBankSpecs_length
  compiledMultiStateBankSpecs_map_fst
  compiledMultiStateBankSpecs_nodup_fst
  sharedMultiStateBankWord_legal
  sharedMultiStateBankWord_unitary
  sharedMultiStateBankIdealMatrix_unitary
  sharedMultiStateBankWord_queries
  sharedMultiStateBankWord_length
  sharedMultiStateBankBill_eq
  sharedMultiStateBankWord_bill_le
  sharedDirectionMatrix_outer_testBit
  sharedDirectionReflection_preserves_outer_wire
  sharedDirectionReflection_preserves_patternMatches_outerSystem
  sharedStateSelectedFrameMatrix
  sharedFlagControlledFrameMatrix_mul_embed
  sharedStateSelectedSeqFrameMatrix
  sharedStateSelectedSeqFrameMatrix_nil
  sharedStateSelectedSeqFrameMatrix_cons
  sharedFlagControlledReflectionSeq_mul_flagFrame_embed
  patternMatrix_selfadjoint
  patternMatrix_mul_self
  sharedStateSelectedBlockIdealMatrix_intertwine
  sharedStateSelectedSeqFrameMatrix_isometry
  sharedMultiStateBank_error_of_bound
  sharedMultiStateBank_error
  sharedStateSelectedBlockIdealMatrix_applyGate_of_ne
  sharedStateSelectedBlockIdealMatrix_applyGate_superposition_of_ne
  sharedMultiStateBankIdealMatrix_applyGate_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_superposition_of_forall_ne
  sharedMultiStateBankIdealMatrix_applyGate_mem_of_nodup
  inner_applyGate_unitary
  inner_sharedRegister_of_ne
  sharedMultiStateBank_orthogonal_of_ne
  sharedCompiledMultiStateBank_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

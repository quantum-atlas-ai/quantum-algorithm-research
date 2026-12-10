import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTreeResources
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLayoutNodes
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompiler
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual shared preparation allocation, whole word and quantum bill

No wire-layout or output-correctness certificate is supplied. This proves
the computed whole word's resources, not yet its preparation error.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

theorem sharedGate_legal_iff {N : ℕ} (g : SharedGate N) :
    finiteWordLegal N (sharedGateCode g) = true ↔ (sharedWires g).Nodup := by
  cases g with
  | base g => exact nativeGate_legal_iff g
  | ch a t =>
    simp [sharedGateCode,sharedWires,controlledHCode,quarterWord,finiteWordAdjoint,
      finiteCodeAdjoint,finiteWordLegal,finiteCodeLegal,Fin.val_inj]

theorem sharedLower_legal_iff {N : ℕ} (word : List (SharedGate N)) :
    finiteWordLegal N (sharedLower word) = true ↔ ∀ g ∈ word, (sharedWires g).Nodup := by
  simp only [sharedLower,finiteWordLegal,List.all_flatMap,List.all_eq_true]
  exact forall₂_congr (fun g _ => by
    simpa [finiteWordLegal,List.all_eq_true] using sharedGate_legal_iff g)

def sharedPreparationWord (s r q : ℕ) (v : List ℚ) : List FiniteGateCode :=
  sharedLower (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q)
    (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q))

def sharedPreparationBill (s r q : ℕ) (v : List ℚ) : ℕ :=
  sharedPreparationCost v (sharedSystem s r q) (sharedLabel s r q)
    (sharedLocal s r q) (sharedWork s r q)

theorem sharedPreparation_requests (s r q : ℕ) (v : List ℚ) (bit pref : ℕ) (p : ℚ)
    (hm : (bit,pref,p) ∈ rowPrefixSchedule (directionMass v) r) :
    bit < r ∧ (sharedTarget s r q bit).val = s+bit ∧
    p = prefixProbability (directionMass v) bit pref ∧ 0 ≤ p ∧ p ≤ 1 ∧
    ((sharedSystem s r q).drop (bit+1)).length = r-(bit+1) := by
  have hb := rowPrefixSchedule_bit_lt (directionMass v) r bit pref p hm
  have hp := direction_request v r bit pref p hm
  exact ⟨hb,sharedTarget_val s r q bit hb,hp.1,hp.2.1,hp.2.2,by simp⟩

theorem sharedPreparationWord_legal (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedPreparationWord s r q v) = true := by
  have hw : q-1 ≤ (sharedWork s r q).length := by
    rw [sharedWork_length]; have h := Nat.le_max_left q r; omega
  have ht : (sharedSystem s r q).length-2 ≤ (sharedWork s r q).length := by
    rw [sharedSystem_length,sharedWork_length]; have h := Nat.le_max_right q r; omega
  have aux (rs : List (ℕ × ℕ × ℚ)) (hr : ∀ a ∈ rs, a.1 < r) :
      finiteWordLegal (sharedWidth s r q) (sharedLower (rs.flatMap (fun (bit,pref,p) =>
        sharedTreeNode p (sharedTarget s r q bit) (sharedLabel s r q) (sharedLocal s r q)
          (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q)
          ((sharedSystem s r q).drop (bit+1)) pref))) = true := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      simp only [List.flatMap_cons, sharedLower_append, finiteWordLegal, List.all_append, Bool.and_eq_true]
      refine ⟨?_,ih (fun b hb => hr b (by simp [hb]))⟩
      exact sharedTreeNode_legal a.2.2 _ _ _ _ _ _ _ a.2.1
        (shared_body_nodup s r q a.1 (hr a (by simp))) (shared_high_test_nodup s r q a.1)
        hw (by simp only [List.length_drop]; omega)
  have hnodes := aux (rowPrefixSchedule (directionMass v) r)
    (fun a ha => rowPrefixSchedule_bit_lt _ _ _ _ _ ha)
  have hsigns := sharedSigns_legal v (sharedSystem s r q) (sharedPrefix s r q)
    (sharedWork s r q) (shared_test_nodup s r q) ht
  simpa only [sharedPreparationWord, sharedPreparationNative, sharedSystem_length,
    sharedLower_append, finiteWordLegal, List.all_append, Bool.and_eq_true,sharedTarget] using And.intro hnodes hsigns

theorem sharedPreparationWord_length (s r q : ℕ) (v : List ℚ) :
    (sharedPreparationWord s r q v).length = sharedPreparationBill s r q v := by
  apply sharedPreparation_length
  · rw [sharedWork_length]; have h := Nat.le_max_left q r; omega
  · rw [sharedSystem_length,sharedWork_length]; have h := Nat.le_max_right q r; omega

theorem sharedPreparationBill_le (s r q : ℕ) (v : List ℚ) :
    sharedPreparationBill s r q v ≤ (2^r-1) *
      (2*(32*r+1)+17*(36*q*(32*q+1)+134*q+186)) + v.length * (2*(32*r+1)+4) := by
  simpa only [sharedSystem_length,sharedPreparationBill] using sharedPreparationCost_le v (sharedSystem s r q)
    (sharedLabel s r q) (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q)
    (sharedWork s r q) (by rw [sharedWork_length]; have h := Nat.le_max_left q r; omega)

theorem sharedPreparation_resources (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedPreparationWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedPreparationWord s r q v)) =
      sharedPreparationBill s r q v ∧
    sharedPreparationBill s r q v ≤ (2^r-1) *
      (2*(32*r+1)+17*(36*q*(32*q+1)+134*q+186)) + v.length * (2*(32*r+1)+4) ∧
    sharedWidth s r q ≤ s+4*r+4*q+7 := by
  have hl := sharedPreparationWord_legal s r q v
  refine ⟨hl,(finite_code_word_determinant_invariant _ _ hl).1,
    (finiteCodeCircuit_counts _ _).1,?_,sharedPreparationBill_le s r q v,sharedWidth_bound s r q⟩
  rw [(finiteCodeCircuit_counts _ _).2,sharedPreparationWord_length]

def sharedReflectionWord (s r q : ℕ) (v : List ℚ) : List FiniteGateCode :=
  sharedLower (sharedReflectionNative
    (sharedPreparationNative v (sharedSystem s r q) (sharedLabel s r q)
      (sharedLocal s r q) (sharedPrefix s r q) (sharedExtra s r q) (sharedWork s r q))
    (sharedReflectFlag s r q) (sharedPrepared s r q) (sharedReflectWork s r q))

def sharedReflectionBill (s r q : ℕ) (v : List ℚ) : ℕ :=
  2*sharedPreparationBill s r q v + 4*sharedPreparedCount r q +
    2*mcxCost (sharedPreparedCount r q)+4

theorem sharedReflectionWord_legal (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedReflectionWord s r q v) = true :=
  sharedReflection_legal _ _ _ _
    ((sharedLower_legal_iff _).mp (sharedPreparationWord_legal s r q v))
    (sharedReflect_layout s r q).1 (sharedReflect_layout s r q).2

theorem sharedReflectionWord_length (s r q : ℕ) (v : List ℚ) :
    (sharedReflectionWord s r q v).length = sharedReflectionBill s r q v := by
  rw [sharedReflectionWord,sharedReflection_length _ _ _ _ (sharedReflect_layout s r q).2]
  change 2*(sharedPreparationWord s r q v).length +
    2*(2*(sharedPrepared s r q).length+mcxCost (sharedPrepared s r q).length)+4 = _
  rw [sharedPreparationWord_length,sharedPrepared_length]
  unfold sharedReflectionBill
  omega

/-- The actual direction-derived Q, with the actual all-prepared reflection;
no layout, completion matrix, cleanup or output-correctness record is input. -/
theorem sharedReflectionWord_matrix (s r q : ℕ) (v : List ℚ) :
    finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) =
      finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v) *
        finiteCodeWordMatrix (sharedWidth s r q) (sharedLower (sharedPatternPhaseNative
          (sharedReflectFlag s r q) (sharedPrepared s r q) 0 (sharedReflectWork s r q))) *
        (finiteCodeWordMatrix (sharedWidth s r q) (sharedPreparationWord s r q v))ᴴ :=
  sharedReflection_matrix _ _ _ _
    ((sharedLower_legal_iff _).mp (sharedPreparationWord_legal s r q v))

theorem sharedReflection_resources (s r q : ℕ) (v : List ℚ) :
    finiteWordLegal (sharedWidth s r q) (sharedReflectionWord s r q v) = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) (sharedReflectionWord s r q v) ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) (sharedReflectionWord s r q v)) =
      sharedReflectionBill s r q v := by
  have hl := sharedReflectionWord_legal s r q v
  refine ⟨hl,(finite_code_word_determinant_invariant _ _ hl).1,
    (finiteCodeCircuit_counts _ _).1,?_⟩
  rw [(finiteCodeCircuit_counts _ _).2,sharedReflectionWord_length]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

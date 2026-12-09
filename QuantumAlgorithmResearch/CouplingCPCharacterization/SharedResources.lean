import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedNative
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Positive literal fees of the extended shared-basis alphabet -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

theorem sharedGate_legal {N : ℕ} (g : SharedGate N) (hd : (sharedWires g).Nodup) :
    finiteWordLegal N (sharedGateCode g) = true := by
  cases g with
  | base g => exact (nativeGate_legal_iff g).mpr hd
  | ch a t => exact controlledHCode_legal N a t (by simpa [sharedWires] using hd)

theorem sharedLower_legal {N : ℕ} (word : List (SharedGate N))
    (hd : ∀ g ∈ word, (sharedWires g).Nodup) :
    finiteWordLegal N (sharedLower word) = true := by
  simp only [sharedLower, finiteWordLegal, List.all_flatMap, List.all_eq_true]
  intro g hg
  simpa [finiteWordLegal, List.all_eq_true] using sharedGate_legal g (hd g hg)

theorem sharedControlledNative_legal {N : ℕ} (c extra : Fin N) (g : SharedGate N)
    (hd : (c :: extra :: sharedWires g).Nodup) :
    finiteWordLegal N (sharedLower (sharedControlledNative c extra g)) = true := by
  cases g with
  | base g => rw [sharedControlledNative_base]; exact nativeControlledGate_legal c extra g hd
  | ch a t =>
    simp [sharedWires] at hd
    rcases hd with ⟨⟨hce,hca,_⟩,⟨hea,het⟩,_⟩
    have ht := toffoliCode_legal N c a extra hca hce (Ne.symm hea)
    have hh := controlledHCode_legal N extra t het
    simpa [sharedControlledNative, sharedLower, sharedGateCode, nativeGateCode,
      finiteWordLegal, List.all_append] using And.intro ht (And.intro hh ht)

theorem sharedControl_legal {N : ℕ} (c extra : Fin N) (word : List (SharedGate N))
    (hd : SharedAdmissible c extra word) :
    finiteWordLegal N (sharedLower (sharedControl c extra word)) = true := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simp only [sharedControl, List.flatMap_cons, sharedLower_append, finiteWordLegal,
      List.all_append, Bool.and_eq_true]
    exact ⟨sharedControlledNative_legal c extra g (hd g (by simp)),
      ih (fun a ha => hd a (by simp [ha]))⟩

def sharedControlCost {N : ℕ} : SharedGate N → ℕ
  | .base g => nativeControlCost g
  | .ch _ _ => 47

theorem sharedControlledNative_length {N : ℕ} (c extra : Fin N) (g : SharedGate N) :
    (sharedLower (sharedControlledNative c extra g)).length = sharedControlCost g := by
  cases g with
  | base g => rw [sharedControlledNative_base]; exact nativeControlledGate_length c extra g
  | ch a t => simp [sharedControlledNative, sharedLower, sharedGateCode, nativeGateCode,
      sharedControlCost, toffoliCode_length, controlledHCode_length]

theorem sharedControl_length {N : ℕ} (c extra : Fin N) (word : List (SharedGate N)) :
    (sharedLower (sharedControl c extra word)).length = (word.map sharedControlCost).sum := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simpa only [sharedControl, List.flatMap_cons, sharedLower_append, List.length_append,
      sharedControlledNative_length, List.map_cons, List.sum_cons] using
      congrArg (fun k => sharedControlCost g + k) ih

theorem sharedControlCost_le {N : ℕ} (g : SharedGate N) :
    sharedControlCost g ≤ 17 * (sharedGateCode g).length := by
  cases g with
  | base g => exact nativeControlCost_le g
  | ch a t => simp [sharedControlCost, sharedGateCode, controlledHCode_length]

theorem sharedControl_length_le {N : ℕ} (c extra : Fin N) (word : List (SharedGate N)) :
    (sharedLower (sharedControl c extra word)).length ≤ 17 * (sharedLower word).length := by
  rw [sharedControl_length]
  induction word with
  | nil => simp [sharedLower]
  | cons g word ih =>
    have hg := sharedControlCost_le g
    simp only [List.map_cons, List.sum_cons, sharedLower, List.flatMap_cons,
      List.length_append]
    change sharedControlCost g + (word.map sharedControlCost).sum ≤
      17 * ((sharedGateCode g).length + (sharedLower word).length)
    omega

theorem sharedLower_preservesBit {N : ℕ} (word : List (SharedGate N)) (w : Fin N)
    (hd : ∀ g ∈ word, (sharedWires g).Nodup ∧ w ∉ sharedWires g) :
    PreservesBit w (finiteCodeWordMatrix N (sharedLower word)) := by
  induction word with
  | nil =>
    intro x y hxy
    have hne : y ≠ x := fun he => hxy (congrFun he w)
    change (1 : Matrix (Reg N) (Reg N) ℂ) y x = 0
    simp [hne]
  | cons g word ih =>
    simp only [sharedLower, List.flatMap_cons, finiteWordMatrix_append]
    exact preservesBit_mul w _ _ (ih (fun a ha => hd a (by simp [ha])))
      (sharedGate_preservesBit g (hd g (by simp)).1 w (hd g (by simp)).2)

theorem sharedControl_extra_clean {N : ℕ} (c extra : Fin N) (word : List (SharedGate N))
    (hd : SharedAdmissible c extra word) (x y : Reg N) (hx : x extra = false)
    (hy : y extra ≠ false) :
    finiteCodeWordMatrix N (sharedLower (sharedControl c extra word)) y x = 0 := by
  have hb := sharedLower_preservesBit word extra (fun g hg =>
    ⟨(hd g hg).of_cons.of_cons, (hd g hg).of_cons.notMem⟩)
  rw [sharedControl_columns c extra word hd x y hx]
  cases hc : x c
  · have hne : y ≠ x := fun he => hy (by simpa [he] using hx)
    simp [hne]
  · exact hb x y (by simpa [hx] using hy)

theorem sharedControl_endpoint {N : ℕ} (c extra : Fin N) (word : List (SharedGate N))
    (hd : SharedAdmissible c extra word) :
    finiteWordLegal N (sharedLower (sharedControl c extra word)) = true ∧
    finiteCodeWordMatrix N (sharedLower (sharedControl c extra word)) ∈
      Matrix.unitaryGroup (Reg N) ℂ ∧
    QueryCount (finiteCodeCircuit N (sharedLower (sharedControl c extra word))) = 0 ∧
    GateCount (finiteCodeCircuit N (sharedLower (sharedControl c extra word))) =
      (word.map sharedControlCost).sum ∧
    (word.map sharedControlCost).sum ≤ 17 * (sharedLower word).length ∧
    ControlledOnClean c extra (finiteCodeWordMatrix N (sharedLower word))
      (finiteCodeWordMatrix N (sharedLower (sharedControl c extra word))) := by
  have hl := sharedControl_legal c extra word hd
  refine ⟨hl, (finite_code_word_determinant_invariant N _ hl).1,
    (finiteCodeCircuit_counts N _).1, ?_, ?_, sharedControl_columns c extra word hd⟩
  · rw [(finiteCodeCircuit_counts N _).2, sharedControl_length]
  · rw [← sharedControl_length c extra word]
    exact sharedControl_length_le c extra word

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

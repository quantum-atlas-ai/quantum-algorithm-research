import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPrefixSchedule
import Mathlib.Data.List.Enum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual outer on-pattern test and its paid native inverse

The negative-control list is selected by little-endian index, as in the
Python emitter. Inversion happens on native X/CX/CCX before lowering.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open Matrix
open scoped Classical

def patternNegative {N : ℕ} (cs : List (Fin N)) (value : ℕ) : List (Fin N) :=
  ((cs.zipIdx).filter (fun p => !value.testBit p.2)).map Prod.fst

def patternMatches {N : ℕ} (cs : List (Fin N)) (value : ℕ) (x : Reg N) : Bool :=
  cs.zipIdx.all (fun p => x p.1 == value.testBit p.2)

def patternCode {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) : List FiniteGateCode := maskedCode c cs (patternNegative cs value) ws

theorem patternNegative_sublist {N : ℕ} (cs : List (Fin N)) (value : ℕ) :
    (patternNegative cs value).Sublist cs := by
  have h := (List.filter_sublist (p := fun p : Fin N × ℕ => !value.testBit p.2)
    (l := cs.zipIdx)).map Prod.fst
  simpa only [patternNegative, List.zipIdx_map_fst] using h

theorem patternNegative_getElem {N : ℕ} (cs : List (Fin N)) (value : ℕ)
    (hd : cs.Nodup) (i : ℕ) (hi : i < cs.length) :
    cs[i] ∈ patternNegative cs value ↔ value.testBit i = false := by
  simp only [patternNegative, List.mem_map, List.mem_filter, and_assoc]
  rw [List.exists_mem_zipIdx']
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨j,hj,hb,he⟩
    have heq : j = i := hd.getElem_inj_iff.mp he
    simpa [heq] using hb
  · intro hb
    exact ⟨i,hi,hb,rfl⟩

theorem patternMatches_eq_mask {N : ℕ} (cs : List (Fin N)) (value : ℕ)
    (hd : cs.Nodup) (x : Reg N) :
    patternMatches cs value x = cs.all (fun v => x v ^^ decide (v ∈ patternNegative cs value)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true, List.forall_mem_iff_getElem,
    List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add]
  apply forall_congr' (fun i => ?_)
  apply forall_congr' (fun hi => ?_)
  simp only [patternNegative_getElem cs value hd i hi]
  cases x cs[i] <;> cases value.testBit i <;> simp

theorem patternCode_action {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (patternCode c cs value ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x c (x c ^^ patternMatches cs value x)) := by
  rw [patternMatches_eq_mask cs value (hd.of_cons.sublist (List.sublist_append_left _ _)) x]
  exact maskedCode_action c cs (patternNegative cs value) ws hd
    ((patternNegative_sublist cs value).nodup (hd.of_cons.sublist (List.sublist_append_left _ _)))
    (patternNegative_sublist cs value).subset hw x hc

theorem patternCode_native_inverse {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) :
    nativeLower (nativeMasked c cs (patternNegative cs value) ws).reverse = patternCode c cs value ws := by
  rw [nativeMasked_reverse, nativeMasked_lower]
  rfl

/-- Sharper actual-emitter workspace contract; the older comparator-style
entry point keeps its existing type for downstream consumers. -/
theorem patternCode_action_minimal {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-2 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (patternCode c cs value ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x c (x c ^^ patternMatches cs value x)) := by
  rw [patternMatches_eq_mask cs value (hd.of_cons.sublist (List.sublist_append_left _ _)) x]
  exact maskedCode_action_minimal c cs (patternNegative cs value) ws hd
    ((patternNegative_sublist cs value).nodup (hd.of_cons.sublist (List.sublist_append_left _ _)))
    (patternNegative_sublist cs value).subset hw x hc

private theorem negative_legal {N : ℕ} (neg : List (Fin N)) :
    finiteWordLegal N (negativeWord neg) = true := by
  simp [finiteWordLegal, negativeWord, List.all_map, finiteCodeLegal]

theorem patternCode_legal {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-2 ≤ ws.length) :
    finiteWordLegal N (patternCode c cs value ws) = true := by
  have hm := mcxCode_legal c cs ws hd hw
  have h₁ := negative_legal (patternNegative cs value)
  have h₂ := negative_legal (patternNegative cs value).reverse
  simp only [finiteWordLegal] at hm h₁ h₂
  simp only [patternCode, maskedCode, finiteWordLegal, List.all_append]
  rw [h₁, hm, h₂]
  rfl

theorem patternCode_length {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hw : cs.length-2 ≤ ws.length) :
    (patternCode c cs value ws).length = 2*(patternNegative cs value).length+mcxCost cs.length := by
  simp [patternCode, maskedCode, negativeWord, mcxCode_length c cs ws hw]
  omega

theorem patternCode_selfadjoint {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-2 ≤ ws.length) :
    (finiteCodeWordMatrix N (patternCode c cs value ws))ᴴ = finiteCodeWordMatrix N (patternCode c cs value ws) := by
  have hn (neg : List (Fin N)) : finiteCodeWordMatrix N (negativeWord neg.reverse) =
      (finiteCodeWordMatrix N (negativeWord neg))ᴴ := by
    have hl : negativeWord neg.reverse = finiteWordAdjoint (negativeWord neg) := by
      simp [negativeWord, finiteWordAdjoint, List.map_reverse, List.map_map, finiteCodeAdjoint]
    rw [hl, finiteWordMatrix_adjoint N _ (negative_legal neg)]
  simp only [patternCode, maskedCode, finiteWordMatrix_append, hn, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mcxCode_selfadjoint c cs ws hd hw, Matrix.mul_assoc]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

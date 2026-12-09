import QuantumAlgorithmResearch.DenseHistory.WireReset
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Entire actual reset leaves, including the conditional-X gate ledger and
the chronological measurement history. No rank-one operator calculation is
repeated: the interface is obtained directly from observedKrausLeaves. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeResetSemantics
open QuantumAlgorithmResearch.DenseHistory
open Matrix
open scoped Classical

/-- The complete selected path of the ACTUAL measure-and-conditional-X
program. The two projectors are its original wire readout projectors. -/
def resetPathLeaf (m : ℕ) : List (Fin m) → Reg m → ObservedKrausLeaf (2^m)
  | [],_ => ⟨1,true,0,0,0,[]⟩
  | j::js,b =>
    let tail := resetPathLeaf m js b
    if b j then
      (tail.prepend (wireResetX m j) 0 1 0 []).prepend
        (Projector (Finset.univ.filter fun i => wireResetLabel m j i=1)) 0 0 1 [(2,1)]
    else tail.prepend
      (Projector (Finset.univ.filter fun i => wireResetLabel m j i=0)) 0 0 1 [(2,0)]

theorem reset_observed_leaves_cons (m : ℕ) (j : Fin m) (js : List (Fin m)) :
    observedKrausLeaves 1 (wireResetWires m (j::js))=
      (observedKrausLeaves 1 (wireResetWires m js)).map
        (fun leaf => leaf.prepend
          (Projector (Finset.univ.filter fun i => wireResetLabel m j i=0)) 0 0 1 [(2,0)])++
      (observedKrausLeaves 1 (wireResetWires m js)).map
        (fun leaf => (leaf.prepend (wireResetX m j) 0 1 0 []).prepend
          (Projector (Finset.univ.filter fun i => wireResetLabel m j i=1)) 0 0 1 [(2,1)]) := by
  norm_num [wireResetWires,observedKrausLeaves,List.ofFn_succ,
    List.map_map,Function.comp_def]

/-- Proof-only indexing of the actual two consecutive leaf blocks. All
outcomes, including zero-probability branches, occupy their original indices. -/
def resetPathIndex (m : ℕ) :
    (js : List (Fin m)) → Reg m → Fin (observedLeafCount (wireResetWires m js))
  | [],_ => ⟨0,by simp [wireResetWires,observedLeafCount]⟩
  | j::js,b =>
    ⟨(if b j then observedLeafCount (wireResetWires m js) else 0)+
      (resetPathIndex m js b).val,by
      let t : ℕ := (resetPathIndex m js b).val
      have ht : t < observedLeafCount (wireResetWires m js) := (resetPathIndex m js b).isLt
      have hc : observedLeafCount (wireResetWires m (j::js))=
          observedLeafCount (wireResetWires m js)+observedLeafCount (wireResetWires m js) := by
        norm_num [wireResetWires,observedLeafCount,Fin.sum_univ_two]
      change (if b j then observedLeafCount (wireResetWires m js) else 0)+t < _
      rw [hc]
      split <;> omega⟩

private theorem reset_observed_leaf_some {D : ℕ} (p : ObservedCircuit (Fin D))
    (i : Fin (observedLeafCount p)) :
    (observedKrausLeaves 1 p)[i.val]?=some (observedLeaf 1 p i) := by
  rw [tensorPauliObservedLeaf_getElem]
  exact List.getElem?_eq_getElem (by rw [observedKrausLeaves_length]; exact i.isLt)

/-- Full record equality, rather than equality of the operator projection.
In particular this fixes the gate count and outcome order used in the
existing initialized-trial receipts. -/
theorem reset_path_leaf_eq (m : ℕ) (js : List (Fin m)) (b : Reg m) :
    observedLeaf 1 (wireResetWires m js) (resetPathIndex m js b)=resetPathLeaf m js b := by
  induction js with
  | nil => simp [wireResetWires,resetPathIndex,resetPathLeaf,observedLeaf,observedKrausLeaves]
  | cons j js ih =>
    have hroot := reset_observed_leaf_some (wireResetWires m (j::js)) (resetPathIndex m (j::js) b)
    have htail := reset_observed_leaf_some (wireResetWires m js) (resetPathIndex m js b)
    rw [reset_observed_leaves_cons] at hroot
    have hb := (resetPathIndex m js b).isLt
    have hl := observedKrausLeaves_length (1 : Operator (2^m)) (wireResetWires m js)
    cases hj : b j
    · have he :
          (observedLeaf 1 (wireResetWires m js) (resetPathIndex m js b)).prepend
            (Projector (Finset.univ.filter fun i => wireResetLabel m j i=0)) 0 0 1 [(2,0)]=
          observedLeaf 1 (wireResetWires m (j::js)) (resetPathIndex m (j::js) b) := by
        apply Option.some.inj
        simpa [resetPathIndex,hj,List.getElem?_append,hl,hb,htail,
          tensorPauliObservedLeaf_getElem] using hroot
      rw [←he,ih]
      simp only [resetPathLeaf,hj,Bool.false_eq_true,if_false]
    · have he :
          ((observedLeaf 1 (wireResetWires m js) (resetPathIndex m js b)).prepend
            (wireResetX m j) 0 1 0 []).prepend
            (Projector (Finset.univ.filter fun i => wireResetLabel m j i=1)) 0 0 1 [(2,1)]=
          observedLeaf 1 (wireResetWires m (j::js)) (resetPathIndex m (j::js) b) := by
        apply Option.some.inj
        simpa [resetPathIndex,hj,List.getElem?_append,hl,hb,htail,
          tensorPauliObservedLeaf_getElem] using hroot
      rw [←he,ih]
      simp only [resetPathLeaf,hj,if_true]

theorem reset_path_fields (m : ℕ) (js : List (Fin m)) (b : Reg m) :
    let leaf := resetPathLeaf m js b
    leaf.accepted=true ∧ leaf.queries=0 ∧ leaf.measurements=js.length ∧
      leaf.gates=(js.filter b).length ∧
      leaf.outcomes=js.map (fun j => (2,if b j then 1 else 0)) := by
  induction js with
  | nil => simp [resetPathLeaf]
  | cons j js ih =>
    obtain ⟨ha,hq,hm,hg,ho⟩ := ih
    cases hb : b j <;>
      simp [resetPathLeaf,hb,Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend,ha,hq,hm,hg,ho]

private theorem reset_path_index_agree (m : ℕ) (js : List (Fin m)) (b c : Reg m)
    (h : resetPathIndex m js b=resetPathIndex m js c) : ∀ j∈js,b j=c j := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hb := (resetPathIndex m js b).isLt
    have hc := (resetPathIndex m js c).isLt
    have he := congrArg Fin.val h
    simp only [resetPathIndex] at he
    have hj : b j=c j := by
      cases hbj : b j <;> cases hcj : c j <;>
        simp_all only [Bool.false_eq_true,if_false,if_true,zero_add]
      all_goals omega
    have ht : resetPathIndex m js b=resetPathIndex m js c := by
      apply Fin.ext
      rw [hj] at he
      omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hj
    · exact ih ht k hk

def resetFullPathIndex (m : ℕ) (b : Reg m) :
    Fin (observedLeafCount (wireResetProgram m)) := resetPathIndex m (List.ofFn id) b

private theorem reset_full_path_bijective (m : ℕ) : Function.Bijective (resetFullPathIndex m) := by
  have hinj : Function.Injective (resetFullPathIndex m) := by
    intro b c he
    funext j
    exact reset_path_index_agree m (List.ofFn id) b c he j
      (List.mem_ofFn.mpr ⟨j,rfl⟩)
  refine ⟨hinj,?_⟩
  by_contra hs
  have hc := Fintype.card_lt_of_injective_not_surjective _ hinj hs
  rw [card_reg,Fintype.card_fin,wire_reset_leaf_count] at hc
  omega

def resetFullPathEquiv (m : ℕ) : Reg m ≃ Fin (observedLeafCount (wireResetProgram m)) :=
  Equiv.ofBijective (resetFullPathIndex m) (reset_full_path_bijective m)

/-- The original reset instrument's actual leaf index is matched with the
whole measurement history, exact conditional-X count and actual operator.
This includes m=0 and never discards a zero-mass history. -/
theorem wire_reset_path_encoding (m : ℕ) :
    ∃ e : Reg m ≃ Fin (observedLeafCount (wireResetProgram m)),
      ∀ b : Reg m,
        let leaf := observedLeaf 1 (wireResetProgram m) (e b)
        leaf=resetPathLeaf m (List.ofFn id) b ∧
        leaf.accepted=true ∧ leaf.queries=0 ∧ leaf.measurements=m ∧
        leaf.gates=((List.ofFn id : List (Fin m)).filter b).length ∧
        leaf.outcomes=List.ofFn (fun j : Fin m => (2,if b j then 1 else 0)) := by
  refine ⟨resetFullPathEquiv m,?_⟩
  intro b
  have he : observedLeaf 1 (wireResetProgram m) (resetFullPathEquiv m b)=
      resetPathLeaf m (List.ofFn id) b := reset_path_leaf_eq m (List.ofFn id) b
  dsimp only
  rw [he]
  obtain ⟨ha,hq,hm,hg,ho⟩ := reset_path_fields m (List.ofFn id) b
  exact ⟨rfl,ha,hq,by simpa only [List.length_ofFn] using hm,hg,
    by simpa only [List.map_ofFn,Function.comp_def,id_eq] using ho⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeResetSemantics

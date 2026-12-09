import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelReset
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The actual measured/reset label channel on all raw matrix units -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix
open scoped BigOperators

/-- Forget only the internal classical record, retaining every actual Kraus leaf. -/
noncomputable def labelEraseChannel {N : ℕ} (ws : List (Fin N)) :
    QuantumChannel (2 ^ N) (2 ^ N) :=
  (observedInstrument 1 (by simp)
    (relabelObserved (bitVecEquiv N) (labelErase ws (.halt false)))
    (relabelObserved_wellFormed _ _ (labelErase_wellFormed ws _ True.intro))).forget

theorem labelErase_leaf_histories {N : ℕ} (ws : List (Fin N)) :
    (List.ofFn (fun i => (observedLeaf 1
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt false))) i).outcomes)) =
      labelEraseHistories ws.length := by
  let e := bitVecEquiv N
  let p := labelErase ws (.halt false)
  have hr := relabelObserved_traces e 1 p (0 : Qatlib.Foundations.PureStateMath.QState (Reg N))
  rw [Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one] at hr
  have hleft : (observedTraces 1 (relabelObserved e p) (relabelState e 0)).map
      Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes = List.ofFn (fun i => (observedLeaf 1 (relabelObserved e p) i).outcomes) := by
    rw [observedTraces_eq_ofFn, List.map_ofFn]
    rfl
  rw [← hleft, hr, List.map_map]
  exact labelErase_histories ws false 0

private theorem sum_history_indicator (l : List (List (ℕ × ℕ)))
    (h : List (ℕ × ℕ)) {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (l.map (fun x => if x = h then A else 0)).sum = l.count h • A := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = h
    · simp [ha, ih, add_mul, add_comm]
    · simp [ha, ih]

/-- This identity covers all raw complex input matrix units, preserving outside
coherences exactly when their measured bits agree. CPTP comes from the same tree. -/
theorem labelEraseChannel_matrixUnit {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup)
    (x y : Reg N) :
    let e := bitVecEquiv N
    (labelEraseChannel ws).map (Matrix.single (e x) (e y) 1) =
      if labelBitHistory ws x = labelBitHistory ws y
      then Matrix.single (e (labelCleared ws x)) (e (labelCleared ws y)) 1 else 0 := by
  let e := bitVecEquiv N
  let p := relabelObserved e (labelErase ws (.halt false))
  dsimp only
  rw [labelEraseChannel, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [observedInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus]
  change (∑ i : Fin (observedLeafCount p),
      (observedLeaf 1 p i).operator * Matrix.single (e x) (e y) 1 *
        (observedLeaf 1 p i).operator.conjTranspose) = _
  have hbranch (i : Fin (observedLeafCount p)) :
      (observedLeaf 1 p i).operator * Matrix.single (e x) (e y) 1 *
        (observedLeaf 1 p i).operator.conjTranspose =
        if (observedLeaf 1 p i).outcomes = labelBitHistory ws x ∧
            (observedLeaf 1 p i).outcomes = labelBitHistory ws y
        then Matrix.single (e (labelCleared ws x)) (e (labelCleared ws y)) 1 else 0 :=
    labelErase_leaf_matrixUnit ws hd false i x y
  simp_rw [hbranch]
  by_cases hxy : labelBitHistory ws x = labelBitHistory ws y
  · simp only [← hxy, and_self, if_true]
    rw [← List.sum_ofFn]
    rw [List.ofFn_comp' (fun i => (observedLeaf 1 p i).outcomes)
      (fun h => if h = labelBitHistory ws x then
        Matrix.single (e (labelCleared ws x)) (e (labelCleared ws y)) 1 else 0)]
    rw [labelErase_leaf_histories, sum_history_indicator]
    rw [List.nodup_iff_count_eq_one.mp (labelEraseHistories_nodup ws.length) _
      (labelBitHistory_mem ws x), one_nsmul]
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro hh
    exact hxy (hh.1.symm.trans hh.2)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

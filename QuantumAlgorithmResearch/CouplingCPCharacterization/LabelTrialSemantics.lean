import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelTrialVector
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelEraseChannel
import QuantumAlgorithmResearch.CouplingCPCharacterization.ObservedMapLaws
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual accepted and failed maps of a bounded-label trial

The mark selects actual syntax-generated Kraus leaves. It never normalizes a
branch, drops a failed history from the full instrument, or assumes a reset map.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
open Matrix
open scoped BigOperators Classical

private noncomputable def markedMap {D : ℕ} (p : ObservedCircuit (Fin D)) (b : Bool) :
    Operator D →ₗ[ℂ] Operator D :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (observedLeafCount p) => (observedLeaf 1 p i).accepted = b),
    conjBranch (observedLeaf 1 p i).operator

private theorem markedMap_list {D : ℕ} (p : ObservedCircuit (Fin D)) (b : Bool) (A : Operator D) :
    markedMap p b A = ((observedKrausLeaves 1 p).map
      (fun l => if l.accepted = b then l.operator * A * l.operator.conjTranspose else 0)).sum := by
  unfold markedMap
  rw [LinearMap.sum_apply, Finset.sum_filter]
  simp only [conjBranch_apply]
  rw [← List.sum_ofFn, List.ofFn_comp' (observedLeaf 1 p)
    (fun l => if l.accepted = b then l.operator * A * l.operator.conjTranspose else 0),
    observedLeaf_ofFn]

private theorem markedMap_gate {D : ℕ} (U : Operator D) (p : ObservedCircuit (Fin D))
    (b : Bool) (A : Operator D) :
    markedMap (.step (.gate U) p) b A = markedMap p b (U * A * U.conjTranspose) := by
  rw [markedMap_list, markedMap_list]
  simp only [observedKrausLeaves, List.map_map, Function.comp_def,
    Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem markedMap_measure {D s : ℕ} (label : Fin D → Fin s)
    (next : Fin s → ObservedCircuit (Fin D)) (b : Bool) (A : Operator D) :
    markedMap (.measure s label next) b A = ∑ o : Fin s,
      let P := Projector (Finset.univ.filter (fun i => label i = o))
      markedMap (next o) b (P * A * P.conjTranspose) := by
  rw [markedMap_list]
  simp only [observedKrausLeaves, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.map_map, Function.comp_def, List.sum_ofFn, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro o _
  simpa only [Matrix.mul_assoc] using (markedMap_list (next o) b
    (Projector (Finset.univ.filter (fun i => label i = o)) * A *
      (Projector (Finset.univ.filter (fun i => label i = o))).conjTranspose)).symm

private theorem markedMap_halt {D : ℕ} (a b : Bool) (A : Operator D) :
    markedMap (.halt a) b A = if a = b then A else 0 := by
  rw [markedMap_list]
  simp [observedKrausLeaves]

private theorem markedMap_prepend {N : ℕ} (word : List FiniteGateCode)
    (p : ObservedCircuit (Reg N)) (b : Bool) (A : Operator (2 ^ N)) :
    markedMap (relabelObserved (bitVecEquiv N) (labelPrepend word p)) b A =
      markedMap (relabelObserved (bitVecEquiv N) p) b
        (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word) * A *
          (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N word)).conjTranspose) := by
  induction word generalizing A with
  | nil => simp [labelPrepend, finiteCodeWordMatrix, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | cons g word ih =>
    change markedMap (.step (.gate (relabelGate (bitVecEquiv N) (finiteCodeMatrix N g)))
      (relabelObserved (bitVecEquiv N) (labelPrepend word p))) b A = _
    rw [markedMap_gate, ih, finite_phase_word_cons, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem markedMap_erase {N : ℕ} (ws : List (Fin N)) (b : Bool) (A : Operator (2 ^ N)) :
    markedMap (relabelObserved (bitVecEquiv N) (labelErase ws (.halt false))) b A =
      if false = b then (labelEraseChannel ws).map A else 0 := by
  let p := relabelObserved (bitVecEquiv N) (labelErase ws (.halt false))
  change markedMap p b A = _
  unfold markedMap
  have ha (i : Fin (observedLeafCount p)) : (observedLeaf 1 p i).accepted = false :=
    labelErase_leaf_accepted ws false i
  by_cases hb : false = b
  · have he : Finset.univ.filter (fun i : Fin (observedLeafCount p) =>
        (observedLeaf 1 p i).accepted = b) = Finset.univ := by simp [ha, hb]
    rw [he, if_pos hb]
    rfl
  · have he : Finset.univ.filter (fun i : Fin (observedLeafCount p) =>
        (observedLeaf 1 p i).accepted = b) = ∅ := by simp [ha, hb]
    rw [he, if_neg hb]
    simp

/-- The actual one-attempt program, including every failed-label bit and its reset. -/
noncomputable def labelTrialProgram {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) : ObservedCircuit (Reg N) :=
  labelRetryCore label flag work n 1

theorem labelTrialProgram_wellFormed {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ)
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) : observedWellFormed (labelTrialProgram label flag work n) := by
  have hg : finiteWordLegal N (labelTrialWord label flag work n) = true := by
    simpa only [labelTrialWord, finiteWordLegal, List.all_append, Bool.and_eq_true] using
      And.intro (labelFairWord_legal label) (labelComparator_legal label flag work hd hw n)
  apply labelPrepend_wellFormed _ _ hg
  intro o
  by_cases ho : o = 0
  · simpa [ho,labelRetryCore] using labelErase_wellFormed ((List.finRange q).map label) (.halt false) True.intro
  · simpa [ho] using labelResetMeasured_wellFormed flag o (.halt true) True.intro

/-- Select a halting mark from real syntax leaves; both marks belong to the full TP instrument. -/
noncomputable def labelTrialBranch {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) (b : Bool) : Operator (2 ^ N) →ₗ[ℂ] Operator (2 ^ N) :=
  markedMap (relabelObserved (bitVecEquiv N) (labelTrialProgram label flag work n)) b

theorem labelTrialBranch_instrument {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ)
    (hp : observedWellFormed (labelTrialProgram label flag work n)) (b : Bool) :
    labelTrialBranch label flag work n b =
      ((observedInstrument 1 (by simp)
        (relabelObserved (bitVecEquiv N) (labelTrialProgram label flag work n))
        (relabelObserved_wellFormed _ _ hp)).coarsen
          (fun i => (observedLeaf 1
            (relabelObserved (bitVecEquiv N) (labelTrialProgram label flag work n)) i).accepted)).branch b :=
  rfl

/-- The physical flag projector, only as a selected-branch operator, never as a unit-cost gate. -/
noncomputable def labelFlagProjector {N : ℕ} (flag : Fin N) (o : Fin 2) : Matrix (Reg N) (Reg N) ℂ :=
  Projector (Finset.univ.filter (fun y => labelReadWire flag y = o))

private theorem labelFlagProjector_relabel {N : ℕ} (flag : Fin N) (o : Fin 2) :
    Projector (Finset.univ.filter (fun y : Fin (2 ^ N) =>
      labelReadWire flag ((bitVecEquiv N).symm y) = o)) =
      relabelGate (bitVecEquiv N) (labelFlagProjector flag o) := by
  ext a b
  simp [labelFlagProjector, Projector, relabelGate, Matrix.reindex_apply,
    Matrix.diagonal_apply]

theorem labelFlagProjector_coordinates {N : ℕ} (flag : Fin N) (o : Fin 2) :
    Projector (Finset.univ.filter (fun y : Fin (2 ^ N) =>
      labelReadWire flag ((bitVecEquiv N).symm y) = o)) =
      relabelGate (bitVecEquiv N) (labelFlagProjector flag o) :=
  labelFlagProjector_relabel flag o

/-- These two actual maps are derived from the same full measured/reset trial. -/
theorem labelTrialBranch_split {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) (A : Operator (2 ^ N)) :
    let e := bitVecEquiv N
    let U := relabelGate e (finiteCodeWordMatrix N (labelTrialWord label flag work n))
    let P0 := relabelGate e (labelFlagProjector flag 0)
    let P1 := relabelGate e (labelFlagProjector flag 1)
    let X := relabelGate e (finiteCodeMatrix N (.x flag.val))
    labelTrialBranch label flag work n false A =
      (labelEraseChannel ((List.finRange q).map label)).map
        (P0 * (U * A * U.conjTranspose) * P0.conjTranspose) ∧
      labelTrialBranch label flag work n true A =
        X * (P1 * (U * A * U.conjTranspose) * P1.conjTranspose) * X.conjTranspose := by
  have h (b : Bool) := markedMap_prepend
    (labelTrialWord label flag work n)
    (.measure 2 (labelReadWire flag) (fun o =>
      if o = 0 then labelErase ((List.finRange q).map label) (.halt false)
      else labelResetMeasured flag o (.halt true))) b A
  have hs (b : Bool) : labelTrialBranch label flag work n b A =
      markedMap (relabelObserved (bitVecEquiv N)
        (.measure 2 (labelReadWire flag) (fun o =>
          if o = 0 then labelErase ((List.finRange q).map label) (.halt false)
          else labelResetMeasured flag o (.halt true)))) b
        (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N (labelTrialWord label flag work n)) * A *
          (relabelGate (bitVecEquiv N) (finiteCodeWordMatrix N (labelTrialWord label flag work n))).conjTranspose) := h b
  constructor <;> rw [hs, relabelObserved, markedMap_measure, Fin.sum_univ_two]
  all_goals simp only [Function.comp_apply, labelFlagProjector_relabel,
    if_neg (by decide : ¬(1 : Fin 2) = 0), labelResetMeasured,
    markedMap_erase, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    labelPrepend, List.foldr_cons, List.foldr_nil, relabelObserved, markedMap_gate,
    markedMap_halt,
    add_zero, zero_add]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

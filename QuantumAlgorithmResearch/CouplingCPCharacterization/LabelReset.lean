import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelObserved
import Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedInstrument
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedRelabel
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Every measured/reset label history, including zero columns

This is the actual observed erase subprogram, not a clean reset operation
supplied as an assumption. Different basis columns use the same outcome list.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix

noncomputable def labelResetState {N : ℕ} (w : Fin N) (o : Fin 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  if o = 0 then ψ else ApplyGate (finiteCodeMatrix N (.x w.val)) ψ

theorem labelResetMeasured_traces {N : ℕ} (w : Fin N) (o : Fin 2)
    (p : ObservedCircuit (Reg N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    observedTraces 1 (labelResetMeasured w o p) ψ =
      (observedTraces 1 p (labelResetState w o ψ)).map
        (fun t => {t with gates := t.gates + if o = 0 then 0 else 1}) := by
  by_cases ho : o = 0
  · simp [labelResetMeasured, labelResetState, ho]
  · rw [labelResetMeasured, if_neg ho, labelPrepend_traces]
    simp [labelResetState, ho, finiteCodeCircuit]

private theorem collapse_basis {N : ℕ} (w : Fin N) (o : Fin 2) (x : Reg N) :
    Collapse (Qatlib.Foundations.PureStateMath.Ket x) (Finset.univ.filter (fun y => labelReadWire w y = o)) =
      if labelReadWire w x = o then Qatlib.Foundations.PureStateMath.Ket x else 0 := by
  funext y
  rw [collapse_apply]
  by_cases hy : y = x
  · subst y
    by_cases hx : labelReadWire w x = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, hx]
  · by_cases hx : labelReadWire w x = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, hy, hx]

private theorem x_basis {N : ℕ} (w : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeMatrix N (.x w.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  simp only [finiteCodeMatrix, dif_pos w.isLt]
  rw [applyGate_wireGate_ket]
  cases h : x w <;> simp [PauliX, permMatrix]

@[simp] theorem labelResetState_zero {N : ℕ} (w : Fin N) (o : Fin 2) :
    labelResetState w o 0 = 0 := by
  by_cases ho : o = 0 <;> simp [labelResetState, ho, ApplyGate, Matrix.mulVec_zero]

/-- Selected measurement plus its conditional X has exactly the actual reset column. -/
theorem labelResetState_collapse_basis {N : ℕ} (w : Fin N) (o : Fin 2) (x : Reg N) :
    labelResetState w o
      (Collapse (Qatlib.Foundations.PureStateMath.Ket x) (Finset.univ.filter (fun y => labelReadWire w y = o))) =
      if labelReadWire w x = o then Qatlib.Foundations.PureStateMath.Ket (Function.update x w false) else 0 := by
  rw [collapse_basis]
  by_cases hx : labelReadWire w x = o
  · rw [if_pos hx, if_pos hx]
    by_cases ho : o = 0
    · have hx0 : x w = false := by
        cases h : x w <;> simp [labelReadWire, h, ho] at hx ⊢
      simp only [labelResetState, if_pos ho]
      rw [← hx0, Function.update_eq_self]
    · have hx1 : x w = true := by
        cases h : x w
        · have ho0 : o = 0 := by simpa [labelReadWire, h] using hx.symm
          exact False.elim (ho ho0)
        · rfl
      rw [labelResetState, if_neg ho, x_basis, hx1]
      rfl
  · rw [if_neg hx, if_neg hx, labelResetState_zero]

/-- All impossible histories remain present, with zero state. -/
theorem labelErase_zero {N : ℕ} (ws : List (Fin N)) (b : Bool) :
    ∀ t ∈ observedTraces 1 (labelErase ws (.halt b)) 0, t.state = 0 := by
  induction ws with
  | nil =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_singleton] at ht
    subst t
    rfl
  | cons w ws ih =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_flatten, List.mem_ofFn] at ht
    obtain ⟨ts, ⟨o, rfl⟩, ht⟩ := ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [labelResetMeasured_traces] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    have hz : Collapse (0 : Qatlib.Foundations.PureStateMath.QState (Reg N))
        (Finset.univ.filter (fun y => labelReadWire w y = o)) = 0 := by
      funext y
      simp [collapse_apply]
    rw [hz, labelResetState_zero] at hv
    exact ih v hv

/-- Erasure does not alter its continuation's halting mark, even on zero histories. -/
theorem labelErase_accepted {N : ℕ} (ws : List (Fin N)) (b : Bool)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ∀ t ∈ observedTraces 1 (labelErase ws (.halt b)) ψ, t.accepted = b := by
  induction ws generalizing ψ with
  | nil =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_singleton] at ht
    subst t
    rfl
  | cons w ws ih =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_flatten, List.mem_ofFn] at ht
    obtain ⟨ts, ⟨o, rfl⟩, ht⟩ := ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [labelResetMeasured_traces] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    exact ih _ v hv

theorem labelErase_leaf_accepted {N : ℕ} (ws : List (Fin N)) (b : Bool)
    (i : Fin (observedLeafCount
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))))) :
    (observedLeaf 1 (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))) i).accepted = b := by
  let e := bitVecEquiv N
  let p := labelErase ws (.halt b)
  let leaf := observedLeaf 1 (relabelObserved e p) i
  have ht : leaf.toTrace (relabelState e (0 : Qatlib.Foundations.PureStateMath.QState (Reg N))) ∈
      observedTraces 1 (relabelObserved e p) (relabelState e 0) := by
    rw [observedTraces_eq_ofFn]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one e, relabelObserved_traces] at ht
  obtain ⟨t, ht, he⟩ := List.mem_map.mp ht
  exact (congrArg Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.accepted he).symm.trans (labelErase_accepted ws b 0 t ht)

def labelCleared {N : ℕ} (ws : List (Fin N)) (x : Reg N) : Reg N :=
  fun w => if w ∈ ws then false else x w

def labelBitHistory {N : ℕ} (ws : List (Fin N)) (x : Reg N) : List (ℕ × ℕ) :=
  ws.map (fun w => (2, (labelReadWire w x).val))

private theorem history_update {N : ℕ} (w : Fin N) (ws : List (Fin N))
    (hw : w ∉ ws) (x : Reg N) :
    labelBitHistory ws (Function.update x w false) = labelBitHistory ws x := by
  apply List.map_congr_left
  intro v hv
  have hne : v ≠ w := by intro he; subst v; exact hw hv
  simp [labelReadWire, Function.update_of_ne hne]

private theorem cleared_cons {N : ℕ} (w : Fin N) (ws : List (Fin N)) (x : Reg N) :
    labelCleared ws (Function.update x w false) = labelCleared (w :: ws) x := by
  funext v
  by_cases hv : v ∈ ws
  · simp [labelCleared, hv]
  · by_cases he : v = w
    · subst v
      simp [labelCleared, hv]
    · simp [labelCleared, hv, he, Function.update_of_ne]

/-- Full restricted Kraus columns of the actual erase tree, paired by the same history.
The other register wires are preserved. No state is renormalized or postselected. -/
theorem labelErase_basis_histories {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup)
    (b : Bool) (x : Reg N) :
    ∀ t ∈ observedTraces 1 (labelErase ws (.halt b)) (Qatlib.Foundations.PureStateMath.Ket x),
      t.state = if t.outcomes = labelBitHistory ws x then Qatlib.Foundations.PureStateMath.Ket (labelCleared ws x) else 0 := by
  induction ws generalizing x with
  | nil =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_singleton] at ht
    subst t
    have hc : labelCleared [] x = x := by funext w; simp [labelCleared]
    simp [labelBitHistory, hc]
  | cons w ws ih =>
    intro t ht
    simp only [labelErase, observedTraces, List.mem_flatten, List.mem_ofFn] at ht
    obtain ⟨ts, ⟨o, rfl⟩, ht⟩ := ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [labelResetMeasured_traces] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    rw [labelResetState_collapse_basis] at hv
    by_cases hx : labelReadWire w x = o
    · rw [if_pos hx] at hv
      have hvstate := ih hd.of_cons (Function.update x w false) v hv
      rw [history_update w ws hd.notMem x, cleared_cons] at hvstate
      change v.state = if (2, o.val) :: v.outcomes = labelBitHistory (w :: ws) x then _ else _
      simpa only [labelBitHistory, List.map_cons, hx, List.cons.injEq, true_and] using hvstate
    · rw [if_neg hx] at hv
      have hvzero := labelErase_zero ws b v hv
      have hhead : (2, o.val) ≠ (2, (labelReadWire w x).val) := by
        intro he
        exact hx (Fin.ext (congrArg Prod.snd he).symm)
      change v.state = if (2, o.val) :: v.outcomes = labelBitHistory (w :: ws) x then _ else _
      simpa only [labelBitHistory, List.map_cons, List.cons.injEq, hhead, false_and, if_false]
        using hvzero

/-- All binary histories, in execution order; zero columns are not filtered. -/
def labelEraseHistories : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | q + 1 => (labelEraseHistories q).map ((2, 0) :: ·) ++
      (labelEraseHistories q).map ((2, 1) :: ·)

/-- Actual erase execution has this full history list on every input vector. -/
theorem labelErase_histories {N : ℕ} (ws : List (Fin N)) (b : Bool)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    (observedTraces 1 (labelErase ws (.halt b)) ψ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes =
      labelEraseHistories ws.length := by
  induction ws generalizing ψ with
  | nil => rfl
  | cons w ws ih =>
    simp only [labelErase, observedTraces, List.ofFn_succ, List.ofFn_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
    simp only [labelResetMeasured_traces, List.map_map, Function.comp_def]
    change ((observedTraces 1 (labelErase ws (.halt b)) _).map
        (fun t => (2, 0) :: t.outcomes)) ++
      ((observedTraces 1 (labelErase ws (.halt b)) _).map
        (fun t => (2, 1) :: t.outcomes)) = _
    rw [show (fun t : BranchTrace (Reg N) => (2, 0) :: t.outcomes) =
        (fun o => (2, 0) :: o) ∘ Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes from rfl,
      show (fun t : BranchTrace (Reg N) => (2, 1) :: t.outcomes) =
        (fun o => (2, 1) :: o) ∘ Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes from rfl,
      ← List.map_map, ← List.map_map, ih, ih]
    rfl

@[simp] theorem labelEraseHistories_length (q : ℕ) :
    (labelEraseHistories q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [labelEraseHistories, ih, pow_succ, Nat.mul_two]

theorem labelEraseHistories_nodup (q : ℕ) : (labelEraseHistories q).Nodup := by
  induction q with
  | zero => simp [labelEraseHistories]
  | succ q ih =>
    have hzero : Function.Injective (fun l : List (ℕ × ℕ) => (2, 0) :: l) :=
      fun _ _ h => (List.cons.inj h).2
    have hone : Function.Injective (fun l : List (ℕ × ℕ) => (2, 1) :: l) :=
      fun _ _ h => (List.cons.inj h).2
    apply (ih.map hzero).append (ih.map hone)
    apply List.disjoint_left.mpr
    intro l hl0 hl1
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hl0
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hl1
    have he := ha.trans hb.symm
    simp at he

theorem labelBitHistory_mem {N : ℕ} (ws : List (Fin N)) (x : Reg N) :
    labelBitHistory ws x ∈ labelEraseHistories ws.length := by
  induction ws with
  | nil => simp [labelBitHistory, labelEraseHistories]
  | cons w ws ih =>
    change (2, (labelReadWire w x).val) :: labelBitHistory ws x ∈
      (labelEraseHistories ws.length).map ((2, 0) :: ·) ++
        (labelEraseHistories ws.length).map ((2, 1) :: ·)
    cases h : x w
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨_, ih, by simp [labelReadWire, h]⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, ih, by simp [labelReadWire, h]⟩

/-- There are exactly 2^q traces, and the one matching an input basis column
occurs exactly once. This prevents an all-zero or duplicated-history certificate. -/
theorem labelErase_complete_histories {N : ℕ} (ws : List (Fin N)) (b : Bool)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) (x : Reg N) :
    (observedTraces 1 (labelErase ws (.halt b)) ψ).length = 2 ^ ws.length ∧
      ((observedTraces 1 (labelErase ws (.halt b)) ψ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes).Nodup ∧
      ((observedTraces 1 (labelErase ws (.halt b)) ψ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes).count
        (labelBitHistory ws x) = 1 := by
  have hh := labelErase_histories ws b ψ
  refine ⟨?_, ?_, ?_⟩
  · have hlen := congrArg List.length hh
    simpa only [List.length_map, labelEraseHistories_length] using hlen
  · rw [hh]
    exact labelEraseHistories_nodup ws.length
  · rw [hh]
    exact List.nodup_iff_count_eq_one.mp (labelEraseHistories_nodup ws.length) _
      (labelBitHistory_mem ws x)

/-- Standard syntax-generated Kraus leaves, with coordinate relabeling only.
This exposes all basis columns to mixed-state/reference consumers without
supplying any reset operator or source certificate as an input. -/
theorem labelErase_leaf_column {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup)
    (b : Bool) (i : Fin (observedLeafCount
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))))) (x : Reg N) :
    let leaf := observedLeaf 1
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))) i
    ApplyGate leaf.operator (relabelState (bitVecEquiv N) (Qatlib.Foundations.PureStateMath.Ket x)) =
      if leaf.outcomes = labelBitHistory ws x
      then relabelState (bitVecEquiv N) (Qatlib.Foundations.PureStateMath.Ket (labelCleared ws x)) else 0 := by
  let e := bitVecEquiv N
  let p := labelErase ws (.halt b)
  let leaf := observedLeaf 1 (relabelObserved e p) i
  have ht : leaf.toTrace (relabelState e (Qatlib.Foundations.PureStateMath.Ket x)) ∈
      observedTraces 1 (relabelObserved e p) (relabelState e (Qatlib.Foundations.PureStateMath.Ket x)) := by
    rw [observedTraces_eq_ofFn]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one e, relabelObserved_traces] at ht
  obtain ⟨t, ht, he⟩ := List.mem_map.mp ht
  have hs : relabelState e t.state = ApplyGate leaf.operator (relabelState e (Qatlib.Foundations.PureStateMath.Ket x)) :=
    congrArg Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.state he
  have ho : t.outcomes = leaf.outcomes := congrArg Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace.outcomes he
  have hstate := labelErase_basis_histories ws hd b x t ht
  rw [ho] at hstate
  change ApplyGate leaf.operator (relabelState e (Qatlib.Foundations.PureStateMath.Ket x)) = _
  rw [← hs, hstate]
  split <;> rfl

private theorem label_relabel_ket {N : ℕ} (x : Reg N) :
    relabelState (bitVecEquiv N) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (bitVecEquiv N x) := by
  funext u
  simp [relabelState_apply, Qatlib.Foundations.PureStateMath.Ket, Equiv.symm_apply_eq]

private theorem conjugate_single_apply {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (x y a b : Fin D) :
    (U * Matrix.single x y 1 * U.conjTranspose : Matrix (Fin D) (Fin D) ℂ) a b =
      U a x * star (U b y) := by
  simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, ite_and]

/-- The same actual leaf acts correctly on every raw matrix unit, including
off-diagonal spectator coherences. The equality does not normalize a branch. -/
theorem labelErase_leaf_matrixUnit {N : ℕ} (ws : List (Fin N)) (hd : ws.Nodup)
    (b : Bool) (i : Fin (observedLeafCount
      (relabelObserved (bitVecEquiv N) (labelErase ws (.halt b))))) (x y : Reg N) :
    let e := bitVecEquiv N
    let leaf := observedLeaf 1 (relabelObserved e (labelErase ws (.halt b))) i
    leaf.operator * Matrix.single (e x) (e y) 1 * leaf.operator.conjTranspose =
      if leaf.outcomes = labelBitHistory ws x ∧ leaf.outcomes = labelBitHistory ws y
      then Matrix.single (e (labelCleared ws x)) (e (labelCleared ws y)) 1 else 0 := by
  let e := bitVecEquiv N
  let leaf := observedLeaf 1 (relabelObserved e (labelErase ws (.halt b))) i
  have hx := labelErase_leaf_column ws hd b i x
  have hy := labelErase_leaf_column ws hd b i y
  simp only [label_relabel_ket] at hx hy
  change ApplyGate leaf.operator (Qatlib.Foundations.PureStateMath.Ket (e x)) =
    if leaf.outcomes = labelBitHistory ws x then Qatlib.Foundations.PureStateMath.Ket (e (labelCleared ws x)) else 0 at hx
  change ApplyGate leaf.operator (Qatlib.Foundations.PureStateMath.Ket (e y)) =
    if leaf.outcomes = labelBitHistory ws y then Qatlib.Foundations.PureStateMath.Ket (e (labelCleared ws y)) else 0 at hy
  change leaf.operator * Matrix.single (e x) (e y) 1 * leaf.operator.conjTranspose =
    if leaf.outcomes = labelBitHistory ws x ∧ leaf.outcomes = labelBitHistory ws y
    then Matrix.single (e (labelCleared ws x)) (e (labelCleared ws y)) 1 else 0
  ext a c
  have hxa := congrFun hx a
  have hyc := congrFun hy c
  change (leaf.operator *ᵥ Qatlib.Foundations.PureStateMath.Ket (e x)) a = _ at hxa
  change (leaf.operator *ᵥ Qatlib.Foundations.PureStateMath.Ket (e y)) c = _ at hyc
  rw [mulVec_ket_apply] at hxa hyc
  change (leaf.operator * Matrix.single (e x) (e y) 1 * leaf.operator.conjTranspose :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) a c = _
  rw [conjugate_single_apply, hxa, hyc]
  by_cases hx0 : leaf.outcomes = labelBitHistory ws x
  · by_cases hy0 : leaf.outcomes = labelBitHistory ws y
    · rw [if_pos hx0, if_pos hy0, if_pos (And.intro hx0 hy0)]
      by_cases ha : a = e (labelCleared ws x) <;>
        by_cases hc : c = e (labelCleared ws y) <;>
          simp [Qatlib.Foundations.PureStateMath.Ket, Matrix.single, ha, hc, eq_comm]
    · have hh : ¬(leaf.outcomes = labelBitHistory ws x ∧
          leaf.outcomes = labelBitHistory ws y) := fun h => hy0 h.2
      rw [if_pos hx0, if_neg hy0, if_neg hh]
      simp
  · have hh : ¬(leaf.outcomes = labelBitHistory ws x ∧
        leaf.outcomes = labelBitHistory ws y) := fun h => hx0 h.1
    rw [if_neg hx0, if_neg hh]
    simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

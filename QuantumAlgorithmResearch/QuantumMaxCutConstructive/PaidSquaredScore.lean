import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromCoordinates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A physical four-entry squared-distance producer.

The four coordinate producers have disjoint workspaces. Their output stacks feed
two actual partial additions, whose output stacks feed the final addition.
All original coordinate tapes and arithmetic residuals are retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScore

inductive Slot where
  | leaf (row col : Bool) (k : PaidEntryFromCoordinates.Slot)
  | rowAdd (row : Bool) (k : PaidFractionAdditionFromCodecs.Slot)
  | final (k : PaidFractionAdditionFromCodecs.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | leaf (row col : Bool) (l : PaidEntryFromCoordinates.Label)
  | rowAdd (row : Bool) (l : PaidFractionAdditionFromCodecs.Label)
  | final (l : PaidFractionAdditionFromCodecs.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.leaf false false default⟩
abbrev Local := (Bool → Bool → PaidEntryFromCoordinates.Local) ×
  (Bool → PaidFractionAdditionFromCodecs.Local) × PaidFractionAdditionFromCodecs.Local
instance : Inhabited Local :=
  ⟨((fun _ _ => (default : PaidEntryFromCoordinates.Local)),
    (fun _ => (default : PaidFractionAdditionFromCodecs.Local)),
    (default : PaidFractionAdditionFromCodecs.Local))⟩
instance : Fintype Local := by
  letI : Fintype PaidEntryFromCoordinates.Local := inferInstance
  letI : Fintype PaidFractionAdditionFromCodecs.Local := inferInstance
  exact inferInstanceAs (Fintype ((Bool → Bool → PaidEntryFromCoordinates.Local) ×
    (Bool → PaidFractionAdditionFromCodecs.Local) × PaidFractionAdditionFromCodecs.Local))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def idx (b : Bool) : Fin 2 := if b then 1 else 0
abbrev leafOutput : PaidEntryFromCoordinates.Slot := .entry (.addition (.emit .output))
abbrev outputSlot : Slot := .final PaidFractionAdditionFromCodecs.outputSlot
def leafCode (row col : Bool) : PaidEntryFromCoordinates.Slot → Slot := .leaf row col
def partialCode (row : Bool) : PaidFractionAdditionFromCodecs.Slot → Slot
  | .first => .leaf row false leafOutput
  | .second => .leaf row true leafOutput
  | k => .rowAdd row k
def finalCode : PaidFractionAdditionFromCodecs.Slot → Slot
  | .first => .rowAdd false PaidFractionAdditionFromCodecs.outputSlot
  | .second => .rowAdd true PaidFractionAdditionFromCodecs.outputSlot
  | k => .final k
def afterLeaf (row col : Bool) : Label :=
  if !col then .leaf row true default
  else if !row then .leaf true false default else .rowAdd false default
def afterPartial (row : Bool) : Label :=
  if row then .final default else .rowAdd true default
def getLeaf (row col : Bool) (v : Local) := v.1 row col
def putLeaf (row col : Bool) (v : Local) (w : PaidEntryFromCoordinates.Local) : Local :=
  (Function.update v.1 row (Function.update (v.1 row) col w), v.2)
def getPartial (row : Bool) (v : Local) := v.2.1 row
def putPartial (row : Bool) (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local :=
  (v.1, Function.update v.2.1 row w, v.2.2)
def getFinal (v : Local) := v.2.2
def putFinal (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local :=
  (v.1, v.2.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .leaf row col l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (leafCode row col) (Label.leaf row col)
      (afterLeaf row col) (getLeaf row col) (putLeaf row col) (PaidEntryFromCoordinates.program l)
  | .rowAdd row l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (partialCode row) (Label.rowAdd row)
      (afterPartial row) (getPartial row) (putPartial row) (PaidFractionAdditionFromCodecs.program l)
  | .final l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt finalCode Label.final .done getFinal putFinal
      (PaidFractionAdditionFromCodecs.program l)
  | .done => .load (fun _ => default) .halt

def entryValue (A B : RedundantPellSelection.Qubit) (row col : Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  RedundantPellSelection.entry A B (idx row) (idx col)
def partialValue (A B : RedundantPellSelection.Qubit) (row : Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (entryValue A B row false) (entryValue A B row true)
def leafInitial (A B : RedundantPellSelection.Qubit) (row col : Bool) :
    PaidEntryFromCoordinates.Slot → Bits :=
  (PaidEntryFromCoordinates.initial
    (A (idx row) (idx col)).1 (B (idx row) (idx col)).1
    (A (idx row) (idx col)).2 (B (idx row) (idx col)).2).stk
def leafFinal (A B : RedundantPellSelection.Qubit) (row col : Bool) :
    PaidEntryFromCoordinates.Slot → Bits :=
  PaidEntryFromCoordinates.finalState
    (A (idx row) (idx col)).1 (B (idx row) (idx col)).1
    (A (idx row) (idx col)).2 (B (idx row) (idx col)).2
def leafBudget (A B : RedundantPellSelection.Qubit) (row col : Bool) : ℕ :=
  PaidEntryFromCoordinates.budget
    (A (idx row) (idx col)).1 (B (idx row) (idx col)).1
    (A (idx row) (idx col)).2 (B (idx row) (idx col)).2
def partialFinal (A B : RedundantPellSelection.Qubit) (row : Bool) :
    PaidFractionAdditionFromCodecs.Slot → Bits :=
  PaidFractionAdditionFromCodecs.finalState (entryValue A B row false) (entryValue A B row true)
def state (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits)
    (partials : Bool → PaidFractionAdditionFromCodecs.Slot → Bits)
    (last : PaidFractionAdditionFromCodecs.Slot → Bits) : Slot → Bits
  | .leaf row col k => leaves row col k
  | .rowAdd row k => partials row k
  | .final k => last k
def setLeaf (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits)
    (row col : Bool) (data : PaidEntryFromCoordinates.Slot → Bits) :=
  Function.update leaves row (Function.update (leaves row) col data)
def clearRow (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits) (row : Bool) :=
  Function.update leaves row (fun col => Function.update (leaves row col) leafOutput [])
def clearLeaves (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits) :=
  fun row col => Function.update (leaves row col) leafOutput []
def clearPartials (partials : Bool → PaidFractionAdditionFromCodecs.Slot → Bits) :=
  fun row => Function.update (partials row) PaidFractionAdditionFromCodecs.outputSlot []
def initial (A B : RedundantPellSelection.Qubit) : Config :=
  ⟨some default, default, state (leafInitial A B) (fun _ _ => []) (fun _ => [])⟩
def finalState (A B : RedundantPellSelection.Qubit) : Slot → Bits :=
  state (clearLeaves (leafFinal A B)) (clearPartials (partialFinal A B))
    (PaidFractionAdditionFromCodecs.finalState (partialValue A B false) (partialValue A B true))
def budget (A B : RedundantPellSelection.Qubit) : ℕ :=
  leafBudget A B false false + leafBudget A B false true +
    leafBudget A B true false + leafBudget A B true true +
    PaidFractionAdditionFromCodecs.budget (entryValue A B false false) (entryValue A B false true) +
    PaidFractionAdditionFromCodecs.budget (entryValue A B true false) (entryValue A B true true) +
    PaidFractionAdditionFromCodecs.budget (partialValue A B false) (partialValue A B true) + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc



private theorem leafCode_inj (row col : Bool) : Function.Injective (leafCode row col) := by
  intro a b h
  exact Slot.leaf.inj h |>.2.2
private theorem partialCode_inj (row : Bool) : Function.Injective (partialCode row) := by
  intro a b h
  cases a <;> cases b <;> simp_all [partialCode]
private theorem finalCode_inj : Function.Injective finalCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [finalCode]

private theorem putLeaf_get (row col : Bool) (v : Local) :
    putLeaf row col v (getLeaf row col v) = v := by
  simp [putLeaf, getLeaf]
private theorem putLeaf_default (row col : Bool) : putLeaf row col default default = default := by
  change (Function.update (fun _ _ => (default : PaidEntryFromCoordinates.Local)) row
    (Function.update (fun _ => default) col default), _) = _
  congr 1
  funext r c
  simp [Function.update]
private theorem putPartial_get (row : Bool) (v : Local) :
    putPartial row v (getPartial row v) = v := by
  simp [putPartial, getPartial]
private theorem putPartial_default (row : Bool) : putPartial row default default = default := by
  change ((fun _ _ => (default : PaidEntryFromCoordinates.Local)),
    Function.update (fun _ => (default : PaidFractionAdditionFromCodecs.Local)) row default,
    (default : PaidFractionAdditionFromCodecs.Local)) =
      ((fun _ _ => (default : PaidEntryFromCoordinates.Local)),
        (fun _ => (default : PaidFractionAdditionFromCodecs.Local)),
        (default : PaidFractionAdditionFromCodecs.Local))
  simp

theorem leaf_output (A B : RedundantPellSelection.Qubit) (row col : Bool) :
    leafFinal A B row col leafOutput = (RedundantGridTable.encode (entryValue A B row col)).reverse :=
  PaidEntryFromCoordinates.output (A (idx row) (idx col)).1 (B (idx row) (idx col)).1
    (A (idx row) (idx col)).2 (B (idx row) (idx col)).2

private theorem leaf_call (A B : RedundantPellSelection.Qubit) (row col : Bool)
    (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits)
    (partials : Bool → PaidFractionAdditionFromCodecs.Slot → Bits)
    (last : PaidFractionAdditionFromCodecs.Slot → Bits)
    (h : leaves row col = leafInitial A B row col) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.leaf row col default), default, state leaves partials last⟩
      ⟨some (afterLeaf row col), default,
        state (setLeaf leaves row col (leafFinal A B row col)) partials last⟩
      (leafBudget A B row col) := by
  have e := lift (leafCode row col) (leafCode_inj row col) (Label.leaf row col)
    (afterLeaf row col) (getLeaf row col) (putLeaf row col)
    (by intros; simp [getLeaf, putLeaf]) (by intros; simp [putLeaf]) (putLeaf_get row col)
    PaidEntryFromCoordinates.program (fun _ => rfl) default
    (state leaves partials last)
    (state (setLeaf leaves row col (leafFinal A B row col)) partials last)
    (leafInitial A B row col) (leafFinal A B row col) default default _
    (PaidEntryFromCoordinates.source_exec
      (A (idx row) (idx col)).1 (B (idx row) (idx col)).1
      (A (idx row) (idx col)).2 (B (idx row) (idx col)).2)
    (by intro k; change leaves row col k = _; rw [h])
    (by intro k; simp [state, leafCode, setLeaf])
    (by
      intro j hj
      cases j with
      | leaf r c k =>
        by_cases hr : r = row
        · subst r
          have hc : c ≠ col := by intro hc; subst c; exact hj k rfl
          simp [state, setLeaf, hc]
        · simp [state, setLeaf, hr]
      | rowAdd _ _ | final _ => rfl)
  simpa only [putLeaf_default, leafBudget] using e

private theorem partial_call (A B : RedundantPellSelection.Qubit) (row : Bool)
    (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits)
    (partials : Bool → PaidFractionAdditionFromCodecs.Slot → Bits)
    (last : PaidFractionAdditionFromCodecs.Slot → Bits)
    (hfirst : leaves row false leafOutput =
      (RedundantGridTable.encode (entryValue A B row false)).reverse)
    (hsecond : leaves row true leafOutput =
      (RedundantGridTable.encode (entryValue A B row true)).reverse)
    (hpartial : partials row = fun _ => []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.rowAdd row default), default, state leaves partials last⟩
      ⟨some (afterPartial row), default,
        state (clearRow leaves row) (Function.update partials row (partialFinal A B row)) last⟩
      (PaidFractionAdditionFromCodecs.budget (entryValue A B row false) (entryValue A B row true)) := by
  have e := lift (partialCode row) (partialCode_inj row) (Label.rowAdd row)
    (afterPartial row) (getPartial row) (putPartial row)
    (by intros; simp [getPartial, putPartial]) (by intros; simp [putPartial]) (putPartial_get row)
    PaidFractionAdditionFromCodecs.program (fun _ => rfl) default
    (state leaves partials last)
    (state (clearRow leaves row) (Function.update partials row (partialFinal A B row)) last)
    (PaidFractionAdditionFromCodecs.initial (entryValue A B row false) (entryValue A B row true)).stk
    (partialFinal A B row) default default _
    (PaidFractionAdditionFromCodecs.source_exec
      (entryValue A B row false) (entryValue A B row true))
    (by
      intro k
      cases k with
      | first => simpa only [state, partialCode, PaidFractionAdditionFromCodecs.initial,
          PaidFractionAdditionFromCodecs.state] using hfirst
      | second => simpa only [state, partialCode, PaidFractionAdditionFromCodecs.initial,
          PaidFractionAdditionFromCodecs.state] using hsecond
      | temp b => cases b <;> simp only [state, partialCode, hpartial,
          PaidFractionAdditionFromCodecs.initial, PaidFractionAdditionFromCodecs.state]
      | addition _ => simp only [state, partialCode, hpartial,
          PaidFractionAdditionFromCodecs.initial, PaidFractionAdditionFromCodecs.state])
    (by
      intro k
      cases k with
      | first | second => simp only [state, partialCode, clearRow, Function.update_self,
          partialFinal, PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state]
      | temp b => cases b <;> simp only [state, partialCode, Function.update_self,
          partialFinal, PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state]
      | addition _ => simp only [state, partialCode, Function.update_self,
          partialFinal, PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state])
    (by
      intro j hj
      cases j with
      | leaf r c k =>
        by_cases hr : r = row
        · subst r
          have hk : k ≠ leafOutput := by
            intro hk
            subst k
            cases c
            · exact hj .first rfl
            · exact hj .second rfl
          simp [state, clearRow, Function.update_of_ne hk]
        · simp [state, clearRow, hr]
      | rowAdd r k =>
        by_cases hr : r = row
        · subst r
          cases k with
          | first | second => simp [state, hpartial, partialFinal,
              PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state]
          | temp b => exact (hj (.temp b) rfl).elim
          | addition k => exact (hj (.addition k) rfl).elim
        · simp [state, hr]
      | final _ => rfl)
  simpa only [putPartial_default] using e

private theorem final_call (A B : RedundantPellSelection.Qubit)
    (leaves : Bool → Bool → PaidEntryFromCoordinates.Slot → Bits)
    (partials : Bool → PaidFractionAdditionFromCodecs.Slot → Bits)
    (hfirst : partials false PaidFractionAdditionFromCodecs.outputSlot =
      (RedundantGridTable.encode (partialValue A B false)).reverse)
    (hsecond : partials true PaidFractionAdditionFromCodecs.outputSlot =
      (RedundantGridTable.encode (partialValue A B true)).reverse) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.final default), default, state leaves partials (fun _ => [])⟩
      ⟨some .done, default, state leaves (clearPartials partials)
        (PaidFractionAdditionFromCodecs.finalState (partialValue A B false) (partialValue A B true))⟩
      (PaidFractionAdditionFromCodecs.budget (partialValue A B false) (partialValue A B true)) := by
  refine lift finalCode finalCode_inj Label.final .done getFinal putFinal
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFromCodecs.program (fun _ => rfl) default _ _ _ _ default default _
    (PaidFractionAdditionFromCodecs.source_exec
      (partialValue A B false) (partialValue A B true)) ?_ ?_ ?_
  · intro k
    cases k with
    | first => simpa only [state, finalCode, PaidFractionAdditionFromCodecs.initial,
        PaidFractionAdditionFromCodecs.state] using hfirst
    | second => simpa only [state, finalCode, PaidFractionAdditionFromCodecs.initial,
        PaidFractionAdditionFromCodecs.state] using hsecond
    | temp b => cases b <;> rfl
    | addition _ => rfl
  · intro k
    cases k with
    | first | second => simp only [state, finalCode, clearPartials, Function.update_self,
        PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state]
    | temp b => cases b <;> rfl
    | addition _ => rfl
  · intro j hj
    cases j with
    | leaf _ _ _ => rfl
    | rowAdd row k =>
      have hk : k ≠ PaidFractionAdditionFromCodecs.outputSlot := by
        intro hk
        subst k
        cases row
        · exact hj .first rfl
        · exact hj .second rfl
      simp [state, clearPartials, Function.update_of_ne hk]
    | final k =>
      cases k with
      | first | second => rfl
      | temp b => exact (hj (.temp b) rfl).elim
      | addition k => exact (hj (.addition k) rfl).elim

theorem source_exec (A B : RedundantPellSelection.Qubit) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A B) ⟨none, default, finalState A B⟩ (budget A B) := by
  let L0 := leafInitial A B
  let L1 := setLeaf L0 false false (leafFinal A B false false)
  let L2 := setLeaf L1 false true (leafFinal A B false true)
  let L3 := setLeaf L2 true false (leafFinal A B true false)
  let L4 := setLeaf L3 true true (leafFinal A B true true)
  let P0 : Bool → PaidFractionAdditionFromCodecs.Slot → Bits := fun _ _ => []
  let P1 := Function.update P0 false (partialFinal A B false)
  let P2 := Function.update P1 true (partialFinal A B true)
  have e0 := leaf_call A B false false L0 P0 (fun _ => []) rfl
  have e1 := leaf_call A B false true L1 P0 (fun _ => []) (by
    simp [L1, L0, setLeaf])
  have e2 := leaf_call A B true false L2 P0 (fun _ => []) (by
    simp [L2, L1, L0, setLeaf])
  have e3 := leaf_call A B true true L3 P0 (fun _ => []) (by
    simp [L3, L2, L1, L0, setLeaf])
  have hL4 : L4 = leafFinal A B := by
    funext row col
    cases row <;> cases col <;> simp [L4, L3, L2, L1, L0, setLeaf]
  have p0 := partial_call A B false L4 P0 (fun _ => [])
    (by rw [hL4]; exact leaf_output A B false false)
    (by rw [hL4]; exact leaf_output A B false true) rfl
  have p1 := partial_call A B true (clearRow L4 false) P1 (fun _ => [])
    (by simpa only [clearRow, Function.update_of_ne (by decide : true ≠ false), hL4]
        using leaf_output A B true false)
    (by simpa only [clearRow, Function.update_of_ne (by decide : true ≠ false), hL4]
        using leaf_output A B true true)
    (by simp [P1, P0])
  have hP2 : P2 = partialFinal A B := by
    funext row
    cases row <;> simp [P2, P1, P0]
  have f := final_call A B (clearRow (clearRow L4 false) true) P2
    (by
      rw [hP2]
      exact PaidFractionAdditionFromCodecs.output
        (entryValue A B false false) (entryValue A B false true))
    (by
      rw [hP2]
      exact PaidFractionAdditionFromCodecs.output
        (entryValue A B true false) (entryValue A B true true))
  have hLc : clearRow (clearRow L4 false) true = clearLeaves (leafFinal A B) := by
    funext row col k
    cases row <;> simp [clearRow, clearLeaves, hL4]
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default,
        state (clearRow (clearRow L4 false) true) (clearPartials P2)
          (PaidFractionAdditionFromCodecs.finalState (partialValue A B false) (partialValue A B true))⟩
      ⟨none, default,
        state (clearRow (clearRow L4 false) true) (clearPartials P2)
          (PaidFractionAdditionFromCodecs.finalState (partialValue A B false) (partialValue A B true))⟩
      1 := ⟨1, rfl, le_rfl⟩
  have run := ((((((e0.trans e1).trans e2).trans e3).trans p0).trans p1).trans f).trans done
  rw [hLc, hP2] at run
  have hlabel : (default : Label) = .leaf false false default := rfl
  simpa only [afterLeaf, afterPartial, Bool.not_false, Bool.not_true, if_true, if_false,
    initial, finalState, budget, L0, P0, hlabel] using run

theorem output (A B : RedundantPellSelection.Qubit) :
    finalState A B outputSlot = (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse := by
  have hvalue : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (partialValue A B false) (partialValue A B true) =
      RedundantPellSelection.squared A B := by
    simp only [partialValue, entryValue, idx, Bool.false_eq_true, if_false, if_true,
      RedundantPellSelection.squared]
  simpa only [finalState, state, outputSlot, hvalue] using
    PaidFractionAdditionFromCodecs.output (partialValue A B false) (partialValue A B true)

theorem source_preserved (A B : RedundantPellSelection.Qubit) (row col component : Bool) :
    finalState A B (.leaf row col (.subtraction component PaidFractionSubtraction.sourceXSlot)) =
      (RedundantGridTable.encode (if component then (A (idx row) (idx col)).2
        else (A (idx row) (idx col)).1)).reverse := by
  cases component <;> rfl

theorem candidate_preserved (A B : RedundantPellSelection.Qubit) (row col component : Bool) :
    finalState A B (.leaf row col (.subtraction component PaidFractionSubtraction.sourceYSlot)) =
      (RedundantGridTable.encode (if component then (B (idx row) (idx col)).2
        else (B (idx row) (idx col)).1)).reverse := by
  cases component <;> rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScore

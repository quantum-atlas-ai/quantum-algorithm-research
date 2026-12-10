import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerModel
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The fixed outer controller's paid chronological-dispatch call. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Matrix Turing


open scoped BigOperators Classical

abbrev DispatchStore := Bank → Bits

def dispatchBanks (b : NativeDispatch.Bank) : Fin (Fintype.card Bank) :=
  Fintype.equivFin Bank (dispatchCode b)

def dispatchLabels (l : NativeDispatch.Label) : Fin (Fintype.card Label) :=
  Fintype.equivFin Label (.dispatch l)

theorem dispatch_code_injective : Function.Injective dispatchCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [dispatchCode]

/-- The saved outside frame is immutable, even if it contains original input,
schedule, native-machine, counter or snapshot tapes of arbitrary lengths. -/
def dispatchFrame (saved : DispatchStore) (S : NativeDispatch.Bank → Bits) : DispatchStore :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame dispatchCode saved S

def lowerDispatchFrame (saved : DispatchStore) (S : NativeDispatch.Bank → Bits) :
    Fin (Fintype.card Bank) → Bits :=
  NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) (dispatchFrame saved S)

theorem dispatch_frame_at (saved : DispatchStore) (S : NativeDispatch.Bank → Bits)
    (k : NativeDispatch.Bank) : lowerDispatchFrame saved S (dispatchBanks k)=S k := by
  simp only [lowerDispatchFrame,dispatchBanks,NativeControllerAssembly.reindexStore,
    Equiv.symm_apply_apply,dispatchFrame]
  exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at dispatchCode saved S dispatch_code_injective k

theorem dispatch_frame_update (saved : DispatchStore) (S : NativeDispatch.Bank → Bits)
    (k : NativeDispatch.Bank) (bits : Bits) :
    lowerDispatchFrame saved (Function.update S k bits)=
      Function.update (lowerDispatchFrame saved S) (dispatchBanks k) bits := by
  unfold lowerDispatchFrame dispatchFrame dispatchBanks
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update dispatchCode saved S dispatch_code_injective,
    NativeControllerAssembly.reindexStore_update]

theorem dispatch_frame_outside (saved : DispatchStore) (S : NativeDispatch.Bank → Bits)
    (b : Bank) (hb : ∀ k,dispatchCode k≠b) :
    lowerDispatchFrame saved S (Fintype.equivFin Bank b)=saved b := by
  simp only [lowerDispatchFrame,NativeControllerAssembly.reindexStore,
    Equiv.symm_apply_apply,dispatchFrame]
  exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside dispatchCode saved S b hb

private theorem dispatch_outer_code (l : NativeDispatch.Label)
    (hd : l≠.done) (hr : l≠.reject) :
    code (.dispatch l)=NativeControllerAssembly.mapInstruction dispatchCode Label.dispatch
      (NativeDispatch.code l) := by
  cases l <;> first | rfl | exact False.elim (hd rfl) | exact False.elim (hr rfl)

private theorem dispatch_classical_code (l : NativeDispatch.Label)
    (body : TM2.Stmt (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local)
    (hc : NativeDispatch.code l=.classical body) :
    code (.dispatch l)=.classical
      (NativeControllerAssembly.mapStmt dispatchCode Label.dispatch body) := by
  have hd : l≠.done := by intro h; subst l; simp [NativeDispatch.code] at hc
  have hr : l≠.reject := by intro h; subst l; simp [NativeDispatch.code] at hc
  rw [dispatch_outer_code l hd hr,hc]
  rfl

private theorem dispatch_mapStmt_comp
    (body : TM2.Stmt (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local) :
    NativeControllerAssembly.mapStmt (Fintype.equivFin Bank) (Fintype.equivFin Label)
      (NativeControllerAssembly.mapStmt dispatchCode Label.dispatch body)=
      NativeControllerAssembly.mapStmt dispatchBanks dispatchLabels body := by
  induction body <;> simp_all [NativeControllerAssembly.mapStmt,dispatchBanks,dispatchLabels]

theorem dispatch_lowered_classical (l : NativeDispatch.Label)
    (body : TM2.Stmt (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local)
    (hc : NativeDispatch.code l=.classical body) :
    lowered.code (dispatchLabels l)=.classical
      (NativeControllerAssembly.mapStmt dispatchBanks dispatchLabels body) := by
  have ho := dispatch_classical_code l body hc
  simp only [lowered,program,NativeControllerAssembly.Program.lower,dispatchLabels,
    Equiv.symm_apply_apply,ho,NativeControllerAssembly.mapInstruction,
    NativeControllerAssembly.lowerInstruction]
  exact congrArg HybridController.Instruction.classical (dispatch_mapStmt_comp body)

theorem dispatch_lowered_known (gate : HybridController.GateTag) :
    lowered.code (dispatchLabels (.issue (.known gate)))=
      .known gate (dispatchLabels (.clearPorts 0 0)) := by
  simp only [lowered,program,NativeControllerAssembly.Program.lower,dispatchLabels,
    Equiv.symm_apply_apply,code,NativeDispatch.code,NativeDispatch.requestInstruction,
    NativeControllerAssembly.mapInstruction,NativeControllerAssembly.lowerInstruction]

theorem dispatch_lowered_forward :
    lowered.code (dispatchLabels (.issue .forward))=
      .forward (dispatchLabels (.clearPorts 0 0)) := by
  simp only [lowered,program,NativeControllerAssembly.Program.lower,dispatchLabels,
    Equiv.symm_apply_apply,code,NativeDispatch.code,NativeDispatch.requestInstruction,
    NativeControllerAssembly.mapInstruction,NativeControllerAssembly.lowerInstruction]

theorem dispatch_lowered_backward :
    lowered.code (dispatchLabels (.issue .backward))=
      .backward (dispatchLabels (.clearPorts 0 0)) := by
  simp only [lowered,program,NativeControllerAssembly.Program.lower,dispatchLabels,
    Equiv.symm_apply_apply,code,NativeDispatch.code,NativeDispatch.requestInstruction,
    NativeControllerAssembly.mapInstruction,NativeControllerAssembly.lowerInstruction]

theorem dispatch_lowered_ports (i : Fin 5) : lowered.operands i=dispatchBanks (.operand i) := rfl

def dispatchConfiguration (n : ℕ) (saved : DispatchStore) (l : Label)
    (v : Local) (S : NativeDispatch.Bank → Bits)
    (X : Operator (HybridController.Dimension n)) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨⟨some (Fintype.equivFin Label l),v,lowerDispatchFrame saved S⟩,X,.running⟩

theorem dispatch_done_run (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (v : Local) (S : NativeDispatch.Bank → Bits)
    (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1
      (dispatchConfiguration n saved (.dispatch .done) v S X)=
      [⟨dispatchConfiguration n saved .label0 v S X,
        {classical:=1},[.classical]⟩] := by
  have hc : lowered.code (Fintype.equivFin Label (.dispatch .done))=
      .classical (.goto (fun _ => Fintype.equivFin Label .label0)) := by
    simp only [lowered,program,NativeControllerAssembly.Program.lower,Equiv.symm_apply_apply,
      code,jump,NativeControllerAssembly.mapInstruction,NativeControllerAssembly.mapStmt,
      NativeControllerAssembly.lowerInstruction]
  change HybridController.run lowered B 1
    ⟨⟨some (Fintype.equivFin Label (.dispatch .done)),v,lowerDispatchFrame saved S⟩,X,.running⟩=_
  rw [HybridController.run,HybridController.step_classical lowered B _ v _ X _ hc]
  simp [HybridController.classicalReceipt,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
    HybridController.run,HybridController.Charge.add,dispatchConfiguration]

private theorem dispatch_requests_append (xs ys : List HybridController.Event) :
    HybridController.requestRecords (xs++ys)=
      HybridController.requestRecords xs++HybridController.requestRecords ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [HybridController.requestRecords,ih]

/-- The original fixed controller executes the paid dispatcher and its real
done-to-label0 continuation. There are no static embedding or runtime-word
certificates among the hypotheses. Dirty incoming ports are genuinely erased.
The outside saved frame is unrestricted and is charged no extra scan factor. -/
theorem dispatch_to_readout (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (ops : List NativeWord.Opcode)
    (ports : Fin 5 → Bits) (v : Local) (X : Operator (HybridController.Dimension n)) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    let W := 1+bytes.length+NativeDispatch.portsTicks ports
    ∃ (ticks : ℕ) (w : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks≤64*W ∧
      charge.public=NativeDispatch.wordPublicCharge ops ∧
      HybridController.requestRecords events=ops ∧
      HybridController.run lowered B (ticks+1)
        (dispatchConfiguration n saved (.dispatch (.boot .emit)) v
          (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] ports) X)=
        [⟨dispatchConfiguration n saved .label0 w
            (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => []))
            (NativeDispatch.wordAction n B ops X),charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] ports⟩=
        some ⟨some .done,w,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] ports⟩+1 ∧
      charge.classical≤NativeDispatch.dispatchResourceCoefficient
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] ports⟩≤
        (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) := by
  dsimp only
  obtain ⟨ticks,w,charge,events,ht,hTicks,hpub,hreq,hRun,hPaid,hClock,hBound,hHeight,hLegal⟩ :=
    NativeDispatch.dispatch_resources lowered dispatchBanks dispatchLabels
      (lowerDispatchFrame saved) (dispatch_frame_at saved) (dispatch_frame_update saved)
      dispatch_lowered_classical dispatch_lowered_ports dispatch_lowered_known
      dispatch_lowered_forward dispatch_lowered_backward B ops ports v X
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let after := NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])
  change HybridController.run lowered B ticks
    (dispatchConfiguration n saved (.dispatch (.boot .emit)) v
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] ports) X)=
    [⟨dispatchConfiguration n saved (.dispatch .done) w after
      (NativeDispatch.wordAction n B ops X),charge,events⟩] at hRun
  let nextCharge := charge.add {classical:=1}
  refine ⟨ticks,w,nextCharge,events++[.classical],ht,hTicks,?_,?_,?_,hPaid,?_,?_,hHeight,?_⟩
  · have he : nextCharge.public=charge.public := by
      cases charge
      simp [nextCharge,HybridController.Charge.add,HybridController.Charge.public]
    exact he.trans hpub
  · simp only [dispatch_requests_append,HybridController.requestRecords,List.append_nil,hreq]
  · rw [HybridController.run_add,hRun]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,dispatch_done_run,
      List.map_cons,List.map_nil]
    rfl
  · change charge.classical+1=_
    rw [hClock]
  · exact Nat.add_le_add_right hBound 1
  · intro hOps event hevent
    rcases List.mem_append.mp hevent with hprev|hlast
    · exact hLegal hOps event hprev
    · have heq : event=HybridController.Event.classical := List.mem_singleton.mp hlast
      subst event
      trivial

theorem dispatch_frame_height (saved : DispatchStore) (S : NativeDispatch.Bank → Bits) :
    ∀ j : Fin (Fintype.card Bank),
      (lowerDispatchFrame saved S j).length ≤ max (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight saved) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S) := by
  intro j
  let b := (Fintype.equivFin Bank).symm j
  by_cases h : ∃ k,dispatchCode k=b
  · obtain ⟨k,hk⟩ := h
    have hj : j=dispatchBanks k := by
      apply (Fintype.equivFin Bank).symm.injective
      simpa only [dispatchBanks,Equiv.symm_apply_apply] using hk.symm
    rw [hj,dispatch_frame_at]
    exact (Finset.le_sup (f:=fun k => (S k).length) (Finset.mem_univ k)).trans
      (Nat.le_max_right _ _)
  · have hout : ∀ k,dispatchCode k≠b := fun k hk => h ⟨k,hk⟩
    have he : j=Fintype.equivFin Bank b := (Equiv.apply_symm_apply _ j).symm
    rw [he,dispatch_frame_outside saved S b hout]
    exact (Finset.le_sup (f:=fun k => (saved k).length) (Finset.mem_univ b)).trans
      (Nat.le_max_left _ _)

/-- Global storage includes the arbitrary saved outside frame. The local
dispatcher bound alone is deliberately not substituted for that quantity. -/
theorem dispatch_frame_stored (saved : DispatchStore) (S : NativeDispatch.Bank → Bits)
    (l : Label) (v : Local) :
    HybridController.storedBits
      ⟨some (Fintype.equivFin Label l),v,lowerDispatchFrame saved S⟩≤
      Fintype.card Bank*max (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight saved) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S) := by
  dsimp only [HybridController.storedBits]
  calc
    _≤∑ _ : Fin (Fintype.card Bank),max (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight saved) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight S) :=
      Finset.sum_le_sum (fun j _ => dispatch_frame_height saved S j)
    _=_ := by simp

/-- Fixed-program version of the prefix transport. Original-input consumers
use the paid run returned by dispatch_to_readout; no code/frame hypotheses
remain, and global storage explicitly keeps the saved outside width. -/
theorem dispatch_paid_prefix (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (ticks j : ℕ)
    (first last : TM2.Cfg (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks first=some last)
    (hl : last.l≠none) (hj : j≤ticks) :
    ∃ (middle : TM2.Cfg (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local)
      (Y : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram j first=some middle ∧ middle.l≠none ∧
      HybridController.run lowered B j
        ⟨NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels first,X,.running⟩=
        [⟨⟨NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels middle,
          Y,.running⟩,charge,events⟩] ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram j first ∧
      HybridController.storedBits
        (NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels middle)≤
        Fintype.card Bank*max (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight saved)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram*j) := by
  obtain ⟨middle,Y,charge,events,hSource,hLive,hRun,hClock,hTapes⟩ :=
    NativeDispatch.paid_prefix_frame lowered dispatchBanks dispatchLabels
      (lowerDispatchFrame saved) (dispatch_frame_at saved) (dispatch_frame_update saved)
      dispatch_lowered_classical dispatch_lowered_known dispatch_lowered_forward dispatch_lowered_backward
      B ticks j first last X hr hl hj
  refine ⟨middle,Y,charge,events,hSource,hLive,hRun,hClock,?_⟩
  have hHeight : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight middle.stk≤
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight first.stk+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram*j :=
    Finset.sup_le (fun k _ => hTapes k)
  have hs := dispatch_frame_stored saved middle.stk (.dispatch .done) middle.var
  exact hs.trans (Nat.mul_le_mul_left _ (max_le_max le_rfl hHeight))

def dispatchActualConfiguration (n : ℕ) (l : Label) (v : Local) (S : DispatchStore)
    (X : Operator (HybridController.Dimension n)) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨⟨some (Fintype.equivFin Label l),v,
    NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) S⟩,X,.running⟩

/-- This is an output-store specification, not a preprocessing operation. The
real dispatcher has paid to erase each old argument and all intermediate data. -/
def dispatchClearedStore (saved : DispatchStore) : DispatchStore
  | .operand _ => []
  | b => saved b

theorem dispatch_cleared_outside (saved : DispatchStore) (b : Bank)
    (hb : ∀ i,b≠.operand i) : dispatchClearedStore saved b=saved b := by
  cases b <;> try rfl
  rename_i i
  exact False.elim (hb i rfl)

theorem dispatch_cleared_lengths (saved : DispatchStore) (b : Bank) :
    (dispatchClearedStore saved b).length≤(saved b).length := by
  cases b <;> simp [dispatchClearedStore]

theorem dispatch_cleared_stored (saved : DispatchStore) (l l' : Label) (v v' : Local) :
    HybridController.storedBits
      ⟨some (Fintype.equivFin Label l'),v',
        NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) (dispatchClearedStore saved)⟩≤
      HybridController.storedBits
      ⟨some (Fintype.equivFin Label l),v,
        NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) saved⟩ := by
  apply Finset.sum_le_sum
  intro j _
  exact dispatch_cleared_lengths saved ((Fintype.equivFin Bank).symm j)

private theorem dispatch_final_frame (saved : DispatchStore) (n : ℕ) (bytes : Bits)
    (hSelected : ∀ k : NativeDispatch.Bank,saved (dispatchCode k)=
      NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun i => saved (.operand i)) k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame dispatchCode saved
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => []))=
      dispatchClearedStore saved := by
  funext b
  by_cases hb : ∃ k,dispatchCode k=b
  · obtain ⟨k,rfl⟩ := hb
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at dispatchCode saved _ dispatch_code_injective]
    have hk := hSelected k
    cases k <;> simp only [dispatchCode,NativeDispatch.bodyStore,dispatchClearedStore] at hk ⊢
    all_goals exact hk.symm
  · have hout : ∀ k,dispatchCode k≠b := fun k hk => hb ⟨k,hk⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside dispatchCode saved _ b hout]
    cases b <;> try rfl
    rename_i i
    exact False.elim (hout (.operand i) rfl)

/-- A call from the ACTUAL current store, not from a host-overwritten frame.
The selected-bank hypothesis is exactly the paid predecessor's content
invariant. Its operand clauses are tautological, so every dirty old operand
is permitted and is included in the real time bound. No run/cost certificate
is required, and the endpoint changes only the five operand tapes. -/
theorem dispatch_from_actual_store (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (ops : List NativeWord.Opcode) (v : Local)
    (X : Operator (HybridController.Dimension n))
    (hSelected : ∀ k : NativeDispatch.Bank,saved (dispatchCode k)=
      NativeDispatch.bodyStore (natBits n++(NativeWord.encodeBlock ops++natBits 0)).reverse
        n.bits [] [] [] (fun i => saved (.operand i)) k) :
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    let W := 1+bytes.length+NativeDispatch.portsTicks (fun i => saved (.operand i))
    ∃ (ticks : ℕ) (w : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks≤64*W ∧
      charge.public=NativeDispatch.wordPublicCharge ops ∧
      HybridController.requestRecords events=ops ∧
      HybridController.run lowered B (ticks+1)
        (dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X)=
        [⟨dispatchActualConfiguration n .label0 w (dispatchClearedStore saved)
          (NativeDispatch.wordAction n B ops X),charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩=
        some ⟨some .done,w,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩+1 ∧
      charge.classical≤NativeDispatch.dispatchResourceCoefficient
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩≤(1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) ∧
      (∀ b,(∀ i,b≠.operand i) → dispatchClearedStore saved b=saved b) ∧
      HybridController.storedBits
        (dispatchActualConfiguration n .label0 w (dispatchClearedStore saved)
          (NativeDispatch.wordAction n B ops X)).classical≤
        HybridController.storedBits
          (dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X).classical := by
  dsimp only
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  have hBefore := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same dispatchCode saved
    (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun i => saved (.operand i)))
    dispatch_code_injective hSelected
  have hAfter := dispatch_final_frame saved n bytes hSelected
  obtain ⟨ticks,w,charge,events,ht,hTicks,hpub,hreq,hRun,hPaid,hClock,hBound,hHeight,hLegal⟩ :=
    dispatch_to_readout n B saved ops (fun i => saved (.operand i)) v X
  change HybridController.run lowered B (ticks+1)
    (dispatchConfiguration n saved (.dispatch (.boot .emit)) v
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun i => saved (.operand i))) X)=
    [⟨dispatchConfiguration n saved .label0 w
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => []))
      (NativeDispatch.wordAction n B ops X),charge,events⟩] at hRun
  have hInitial : dispatchConfiguration n saved (.dispatch (.boot .emit)) v
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun i => saved (.operand i))) X=
      dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X := by
    unfold dispatchConfiguration dispatchActualConfiguration lowerDispatchFrame dispatchFrame
    rw [hBefore]
  have hFinal : dispatchConfiguration n saved .label0 w
      (NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => []))
      (NativeDispatch.wordAction n B ops X)=
      dispatchActualConfiguration n .label0 w (dispatchClearedStore saved)
        (NativeDispatch.wordAction n B ops X) := by
    unfold dispatchConfiguration dispatchActualConfiguration lowerDispatchFrame dispatchFrame
    rw [hAfter]
  rw [hInitial,hFinal] at hRun
  exact ⟨ticks,w,charge,events,ht,hTicks,hpub,hreq,hRun,hPaid,hClock,hBound,hHeight,hLegal,
    dispatch_cleared_outside saved,
    dispatch_cleared_stored saved (.dispatch (.boot .emit)) .label0 v w⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

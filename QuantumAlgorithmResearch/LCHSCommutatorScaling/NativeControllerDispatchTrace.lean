import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatch
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerNotes
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Event support of the actual paid dispatch trajectory. This is a companion
to paid_run_frame, not a global no-note hypothesis on the enclosing program.
The live paid source run rules out crossing done/reject; every reached source
instruction is classical, known, ordinary-forward or ordinary-backward.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch.Trace
open Turing Matrix

open scoped Classical BigOperators

def NoNotes (events : List HybridController.Event) : Prop :=
  ∀ (mark : HybridController.Mark) (snapshot : HybridController.Snapshot),
    HybridController.Event.note mark snapshot ∉ events

theorem no_notes_append (a b : List HybridController.Event)
    (ha : NoNotes a) (hb : NoNotes b) : NoNotes (a++b) := by
  intro mark snapshot hmem
  rcases List.mem_append.mp hmem with hmem|hmem
  · exact ha mark snapshot hmem
  · exact hb mark snapshot hmem

theorem no_notes_classical (ticks : ℕ) : NoNotes (List.replicate ticks .classical) := by
  intro mark snapshot
  simp

private theorem source_live (t : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram t first = some last) (hl : last.l ≠ none) :
    first.l ≠ none := by
  intro hf
  cases t with
  | zero =>
    have he : first = last := Option.some.inj hr
    exact hl (he ▸ hf)
  | succ t =>
    rcases first with ⟨q,v,S⟩
    change q = none at hf
    subst q
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr

section Framed
variable {pc bankCount n : ℕ}
    (P : HybridController.Program pc bankCount)
    (banks : Bank → Fin bankCount) (labels : Label → Fin pc)
    (E : (Bank → Bits) → Fin bankCount → Bits)
    (hE : ∀ S k,E S (banks k) = S k)
    (hupdate : ∀ S k bits,E (Function.update S k bits) = Function.update (E S) (banks k) bits)
    (hcode : ∀ l body,code l = .classical body →
      P.code (labels l) = .classical (NativeControllerAssembly.mapStmt banks labels body))
    (hknown : ∀ gate,P.code (labels (.issue (.known gate))) =
      .known gate (labels (.clearPorts 0 0)))
    (hforward : P.code (labels (.issue .forward)) = .forward (labels (.clearPorts 0 0)))
    (hbackward : P.code (labels (.issue .backward)) = .backward (labels (.clearPorts 0 0)))

include hcode hknown hforward hbackward in
/-- Support at one actually live paid label. The enclosing program may contain
arbitrary checkpoint instructions at labels outside this paid trajectory. -/
theorem paid_step_no_notes (B : Matrix (Reg n) (Reg n) ℂ) (l : Label)
    (v : Local) (S : Bank → Bits) (X : Operator (HybridController.Dimension n))
    (hne : paidProgram l ≠ .halt) :
    ∀ receipt ∈ HybridController.step P B
      ⟨NativeControllerEmbedding.frameConfig E labels ⟨some l,v,S⟩,X,.running⟩,
      NoNotes receipt.events := by
  by_cases his : ∃ request,l = .issue request
  · obtain ⟨request,rfl⟩ := his
    cases request with
    | known gate =>
      simp [HybridController.step,NativeControllerEmbedding.frameConfig,hknown,
        HybridController.single,NoNotes]
    | forward =>
      simp [HybridController.step,NativeControllerEmbedding.frameConfig,hforward,
        HybridController.single,NoNotes]
    | backward =>
      simp [HybridController.step,NativeControllerEmbedding.frameConfig,hbackward,
        HybridController.single,NoNotes]
  · have hc : ∃ body,code l = .classical body := by
      cases l <;> first
        | exact ⟨_,rfl⟩
        | exact False.elim (his ⟨_,rfl⟩)
        | exact False.elim (hne rfl)
    obtain ⟨body,hbody⟩ := hc
    change ∀ receipt ∈ HybridController.step P B ⟨⟨some (labels l),v,E S⟩,X,.running⟩,
      NoNotes receipt.events
    rw [HybridController.step_classical P B (labels l) v (E S) X
      (NativeControllerAssembly.mapStmt banks labels body) (hcode l body hbody)]
    intro receipt hreceipt
    have he : receipt = HybridController.classicalReceipt
        (TM2.stepAux (NativeControllerAssembly.mapStmt banks labels body) v (E S)) X 1
        (1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (NativeControllerAssembly.mapStmt banks labels body) v (E S)) :=
      List.mem_singleton.mp hreceipt
    rw [he]
    exact no_notes_classical 1

include hE hupdate hcode hknown hforward hbackward in
/-- A companion to paid_run_frame retaining its actual event-support fact.
The existing one-step frame execution supplies the exact intermediate frame;
no field parsing, gate semantics, or complete dispatcher execution is redone. -/
theorem paid_run_frame_no_notes (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks first = some last) (hl : last.l ≠ none) :
    ∃ (Y : Operator (HybridController.Dimension n)) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      HybridController.run P B ticks
        ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩ =
        [⟨⟨NativeControllerEmbedding.frameConfig E labels last,Y,.running⟩,charge,events⟩] ∧
      NoNotes events := by
  induction ticks generalizing first X with
  | zero =>
    have he : first = last := Option.some.inj hr
    subst first
    refine ⟨X,{},[],rfl,?_⟩
    intro mark snapshot
    simp
  | succ ticks ih =>
    rcases first with ⟨q,v,S⟩
    cases q with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step] at hr
    | some l =>
      let next := TM2.stepAux (paidProgram l) v S
      have hs : TM2.step paidProgram ⟨some l,v,S⟩ = some next := rfl
      have htail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks next = some last := by
        simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hr
      have hnext : next.l ≠ none := source_live ticks next last htail hl
      have hne : paidProgram l ≠ .halt := by
        intro hh
        apply hnext
        change (TM2.stepAux (paidProgram l) v S).l = none
        simp only [hh]
        rfl
      have hone : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram 1 ⟨some l,v,S⟩ = some next := by
        simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some]
      obtain ⟨Y,price,events,hRunOne,_hClock⟩ :=
        paid_run_frame P banks labels E hE hupdate hcode hknown hforward hbackward
          B 1 ⟨some l,v,S⟩ next X hone hnext
      rw [NativeController.controller_run_one] at hRunOne
      have hfirst : NoNotes events := by
        apply paid_step_no_notes P banks labels E hcode hknown hforward hbackward
          B l v S X hne
          ⟨⟨NativeControllerEmbedding.frameConfig E labels next,Y,.running⟩,price,events⟩
        rw [hRunOne]
        exact List.mem_singleton_self _
      obtain ⟨Z,rest,restEvents,hRest,hRestNotes⟩ := ih next Y htail
      refine ⟨Z,price.add rest,events++restEvents,?_,no_notes_append events restEvents hfirst hRestNotes⟩
      rw [HybridController.run,hRunOne]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hRest,List.map_cons,List.map_nil]

include hE hupdate hcode hknown hforward hbackward in
/-- Event support of ANY receipt already proved to be this same actual run.
Singleton uniqueness transports the companion result to existing consumers. -/
theorem paid_run_no_notes (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ)
    (first last : TM2.Cfg (fun _ : Bank => Bool) Label Local)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun paidProgram ticks first = some last) (hl : last.l ≠ none)
    (receipt : HybridController.Execution pc bankCount n)
    (hRun : HybridController.run P B ticks
      ⟨NativeControllerEmbedding.frameConfig E labels first,X,.running⟩ = [receipt]) :
    NoNotes receipt.events := by
  obtain ⟨Y,charge,events,hActual,hNoNotes⟩ :=
    paid_run_frame_no_notes P banks labels E hE hupdate hcode hknown hforward hbackward
      B ticks first last X hr hl
  have he : receipt = ⟨⟨NativeControllerEmbedding.frameConfig E labels last,Y,.running⟩,charge,events⟩ :=
    (List.cons.inj (hRun.symm.trans hActual)).1
  rw [he]
  exact hNoNotes

end Framed
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeDispatch.Trace

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.DispatchTrace
open Turing Matrix


open scoped Classical BigOperators

/-- Actual-controller specialization, including its paid done-to-label0
continuation. It applies to a receipt obtained from an existing closed dispatch
consumer by equality of this SAME actual run, with no new event certificate. -/
theorem paid_to_readout_no_notes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (ticks : ℕ)
    (first : TM2.Cfg (fun _ : NativeDispatch.Bank => Bool) NativeDispatch.Label Local)
    (w : Local) (after : NativeDispatch.Bank → Bits)
    (X : Operator (HybridController.Dimension n))
    (receipt : HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n)
    (hPaid : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks first =
      some ⟨some .done,w,after⟩)
    (hRun : HybridController.run lowered B (ticks+1)
      ⟨NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels first,X,.running⟩ =
        [receipt]) : NativeDispatch.Trace.NoNotes receipt.events := by
  obtain ⟨Y,charge,events,hActual,hNoNotes⟩ :=
    NativeDispatch.Trace.paid_run_frame_no_notes lowered dispatchBanks dispatchLabels
      (lowerDispatchFrame saved) (dispatch_frame_at saved) (dispatch_frame_update saved)
      dispatch_lowered_classical dispatch_lowered_known dispatch_lowered_forward dispatch_lowered_backward
      B ticks first ⟨some .done,w,after⟩ X hPaid (by simp)
  have hFull : HybridController.run lowered B (ticks+1)
      ⟨NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels first,X,.running⟩ =
      [⟨dispatchConfiguration n saved .label0 w after Y,
        charge.add {classical := 1},events++[.classical]⟩] := by
    rw [HybridController.run_add,hActual]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B 1
      (dispatchConfiguration n saved (.dispatch .done) w after Y)).map
        (HybridController.Frontier.appendReceipt
          ⟨dispatchConfiguration n saved (.dispatch .done) w after Y,charge,events⟩) = _
    rw [dispatch_done_run]
    rfl
  have he : receipt = ⟨dispatchConfiguration n saved .label0 w after Y,
      charge.add {classical := 1},events++[.classical]⟩ :=
    (List.cons.inj (hRun.symm.trans hFull)).1
  rw [he]
  exact NativeDispatch.Trace.no_notes_append events [.classical] hNoNotes
    (NativeDispatch.Trace.no_notes_classical 1)

/-- Ready-to-use companion of dispatch_from_actual_store. Its existing hPaid
and hRun witnesses suffice: the selected-port invariant merely identifies
the actual saved input with the paid source frame. No decoder is executed in
this interpretation bridge, and no global noNotes property is assumed.
-/
theorem actual_dispatch_no_notes (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (saved : DispatchStore) (ops : List NativeWord.Opcode) (v : Local)
    (X : Operator (HybridController.Dimension n)) (ticks : ℕ) (w : Local)
    (receipt : HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n)
    (hSelected : ∀ k : NativeDispatch.Bank,saved (dispatchCode k) =
      NativeDispatch.bodyStore (natBits n++(NativeWord.encodeBlock ops++natBits 0)).reverse
        n.bits [] [] [] (fun i => saved (.operand i)) k)
    (hPaid : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
      ⟨some (.boot .emit),v,
        NativeDispatch.bodyStore (natBits n++(NativeWord.encodeBlock ops++natBits 0)).reverse
          n.bits [] [] [] (fun i => saved (.operand i))⟩ =
        some ⟨some .done,w,
          NativeDispatch.bodyStore (natBits n++(NativeWord.encodeBlock ops++natBits 0)).reverse
            n.bits [] [] [] (fun _ => [])⟩)
    (hRun : HybridController.run lowered B (ticks+1)
      (dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X) = [receipt]) :
    NativeDispatch.Trace.NoNotes receipt.events := by
  let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
  let before := NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun i => saved (.operand i))
  let after := NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame dispatchCode saved before = saved :=
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same dispatchCode saved before dispatch_code_injective hSelected
  have hInitial :
      (⟨NativeControllerEmbedding.frameConfig (lowerDispatchFrame saved) dispatchLabels
        ⟨some (.boot .emit),v,before⟩,X,.running⟩ :
        HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n) =
        dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X := by
    simp only [NativeControllerEmbedding.frameConfig,lowerDispatchFrame,dispatchFrame,
      dispatchActualConfiguration,dispatchLabels,Option.map_some,hframe]
  apply paid_to_readout_no_notes B saved ticks ⟨some (.boot .emit),v,before⟩ w after X receipt hPaid
  rw [hInitial]
  exact hRun

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.DispatchTrace

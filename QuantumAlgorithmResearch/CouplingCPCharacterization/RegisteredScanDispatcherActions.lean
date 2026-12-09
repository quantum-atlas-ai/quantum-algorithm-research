import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherCore
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherPrefix
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Actual branch calls and paid action-mode packaging in the same
dispatcher program. Prefix selection/restoration is proved separately. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherActions
set_option autoImplicit false
open Turing
open RegisteredScanDispatcherCore

theorem done_call (out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,replyOnly out⟩
      ⟨none,v,replyOnly out⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem gate_call (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.gate .header),v,readerOnly
        (RegisteredScanGatePacketMachine.header++RegisteredScanGateRecord.bits g++tail)⟩
      ⟨some (.seedAction .gate),last,bankOnly .output
        (RegisteredScanGateRecord.bits g++RegisteredScanGatePacketMachine.header++tail).reverse⟩
      (10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) := by
  obtain ⟨last,⟨ticks,hr,hc⟩,_⟩ := RegisteredScanGatePacketMachine.packet_complete g tail (getGate v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution gateCode Label.gate (.seedAction .gate) getGate putGate
    gateFrame gateFrame_at gateFrame_update getGate_put putGate_put
    RegisteredScanGatePacketMachine.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putGate_get,gateFrame_initial,gateFrame_output] at hN hNC
  exact ⟨putGate v last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem measure_call (wire : ℕ) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.measure .start),v,readerOnly (RegisteredScanMeasureMachine.header++natBits wire++tail)⟩
      ⟨some (.seedAction .measure),last,bankOnly .cfg (RegisteredScanMeasureMachine.response wire tail).reverse⟩
      (1000000*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanMeasureMachine.complete_poly wire tail (getMeasure v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution measureCode Label.measure (.seedAction .measure) getMeasure putMeasure
    measureFrame measureFrame_at measureFrame_update getRepeat_put putRepeat_put
    RegisteredScanMeasureMachine.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putRepeat_get,measureFrame_initial,measureFrame_output] at hN hNC
  exact ⟨putMeasure v last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem trivial_call (kind : RegisteredScanTrivialMachine.Kind) (tail : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.trivial .start),v,readerOnly (RegisteredScanTrivialMachine.prefixBits kind++tail)⟩
      ⟨none,putIO v none,replyOnly (RegisteredScanTrivialMachine.replyBits kind tail).reverse⟩
      (20000*(1+tail.length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := RegisteredScanTrivialMachine.complete_poly kind tail (getIO v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution trivialCode Label.trivial .done getIO putIO
    trivialFrame trivialFrame_at trivialFrame_update getIO_put putIO_put
    RegisteredScanTrivialMachine.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,trivialFrame_initial,trivialFrame_output] at hN hNC
  have hT : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.trivial .start),v,readerOnly (RegisteredScanTrivialMachine.prefixBits kind++tail)⟩
      ⟨some .done,putIO v none,replyOnly (RegisteredScanTrivialMachine.replyBits kind tail).reverse⟩
      (10000*(1+tail.length)^2) := ⟨ticks,hN,hNC.trans_le hc⟩
  have h := hT.trans (done_call (RegisteredScanTrivialMachine.replyBits kind tail).reverse (putIO v none))
  have hsq : 1 ≤ (1+tail.length)^2 := Nat.one_le_pow 2 _ (by omega)
  exact h.mono (by omega)

def actionBank : Action → CommonSlot | .gate => .output | .measure => .cfg
def actionStore (kind : Action) (source temporary reply : Bits) : Slot → Bits := fun k =>
  if k=.bank (actionBank kind) then source else if k=.temporary then temporary
  else if k=.reply then reply else []

theorem actionStore_source (kind : Action) (bits : Bits) :
    actionStore kind bits [] []=bankOnly (actionBank kind) bits := by
  funext k; cases kind <;> cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem actionStore_final (kind : Action) (bits : Bits) :
    actionStore kind [] [] bits=replyOnly bits := by
  funext k; cases kind <;> cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem actionStore_reply (kind : Action) (source temporary reply : Bits) :
    actionStore kind source temporary reply .reply=reply := by cases kind <;> rfl
theorem actionStore_update_reply (kind : Action) (source temporary reply bs : Bits) :
    Function.update (actionStore kind source temporary reply) .reply bs=
      actionStore kind source temporary bs := by
  funext k; cases kind <;> cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem seed_action_call (kind : Action) (source : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.seedAction kind),v,bankOnly (actionBank kind) source⟩
      ⟨some (.move (.actionOut kind) 0),v,actionStore kind source [] [false,true]⟩ 9 := by
  rw [← actionStore_source]
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushReply,TM2.stepAux,actionStore_reply,actionStore_update_reply]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushReply,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      actionStore_reply,actionStore_update_reply]

def outFrame (kind : Action) (reply : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  actionStore kind (S 0) (S 1) reply
theorem outFrame_at (kind : Action) (reply : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    outFrame kind reply S (moveCode (.actionOut kind) k)=S k := by
  cases kind <;> fin_cases k <;> rfl
theorem outFrame_update (kind : Action) (reply : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    outFrame kind reply (Function.update S k bs)=
      Function.update (outFrame kind reply S) (moveCode (.actionOut kind) k) bs := by
  funext j; cases kind <;> fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem outFrame_pair (kind : Action) (reply a d : Bits) :
    outFrame kind reply (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=actionStore kind a d reply := rfl

theorem out_call (kind : Action) (a d reply : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move (.actionOut kind) 0),v,actionStore kind a d reply⟩
      ⟨some (.move .actionReply 0),putIO v none,actionStore kind [] (a.reverse++d) reply⟩
      (a.length*(2*(a.length+d.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (moveCode (.actionOut kind)) (Label.move (.actionOut kind))
    (moveNext (.actionOut kind)) getIO putIO (outFrame kind reply) (outFrame_at kind reply)
    (outFrame_update kind reply) getIO_put putIO_put
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (a.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run a d (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,outFrame_pair,moveNext] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

def replyFrame (kind : Action) (source : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  actionStore kind source (S 0) (S 1)
theorem replyFrame_at (kind : Action) (source : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    replyFrame kind source S (moveCode .actionReply k)=S k := by
  cases kind <;> fin_cases k <;> rfl
theorem replyFrame_update (kind : Action) (source : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    replyFrame kind source (Function.update S k bs)=
      Function.update (replyFrame kind source S) (moveCode .actionReply k) bs := by
  funext j; cases kind <;> fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem replyFrame_pair (kind : Action) (source a d : Bits) :
    replyFrame kind source (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=actionStore kind source a d := rfl

theorem reply_call (kind : Action) (source a d : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move .actionReply 0),v,actionStore kind source a d⟩
      ⟨some .done,putIO v none,actionStore kind source [] (a.reverse++d)⟩
      (a.length*(2*(a.length+d.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (moveCode .actionReply) (Label.move .actionReply)
    (moveNext .actionReply) getIO putIO (replyFrame kind source) (replyFrame_at kind source)
    (replyFrame_update kind source) getIO_put putIO_put
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (a.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run a d (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,replyFrame_pair,moveNext] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

/-- Two genuine transfers prepend the action mode while clearing both the
old branch output and the intermediate bank. Pushing the mode directly on
the old reversed output would give the wrong order. -/
theorem action_adapter (kind : Action) (action : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.seedAction kind),v,bankOnly (actionBank kind) action.reverse⟩
      ⟨none,putIO v none,replyOnly ([true,false]++action).reverse⟩
      (1000*(1+action.length)^2) := by
  have hS := seed_action_call kind action.reverse v
  have hO := out_call kind action.reverse [] [false,true] v
  simp only [List.reverse_reverse,List.append_nil] at hO
  have hR := reply_call kind [] action [false,true] (putIO v none)
  rw [putIO_put] at hR
  have hD := done_call (action.reverse++[false,true]) (putIO v none)
  rw [← actionStore_final kind] at hD
  have h := ((hS.trans hO).trans hR).trans hD
  have hsq : 1 ≤ (1+action.length)^2 := Nat.one_le_pow 2 _ (by omega)
  have hlin : 1+action.length ≤ (1+action.length)^2 := Nat.le_pow (by decide)
  have hb : 9+(action.reverse.length*(2*(action.reverse.length+0)+5)+3)+
      (action.length*(2*(action.length+[false,true].length)+5)+3)+1 ≤
      1000*(1+action.length)^2 := by
    simp only [List.length_reverse,List.length_nil,List.length_cons]
    nlinarith
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil,List.nil_append,List.cons_append,
    List.append_assoc,actionStore_final] using h.mono hb

theorem gate_complete (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.gate .header),v,readerOnly
        (RegisteredScanGatePacketMachine.header++RegisteredScanGateRecord.bits g++tail)⟩
      ⟨none,last,replyOnly ([true,false]++RegisteredScanGateRecord.bits g++
        RegisteredScanGatePacketMachine.header++tail).reverse⟩
      (1000000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) := by
  obtain ⟨last,hG⟩ := gate_call g tail v
  have hA := action_adapter .gate
    (RegisteredScanGateRecord.bits g++RegisteredScanGatePacketMachine.header++tail) last
  have h := hG.trans hA
  have harg : 1+(RegisteredScanGateRecord.bits g++RegisteredScanGatePacketMachine.header++tail).length ≤
      4*(1+(RegisteredScanGateRecord.bits g).length+tail.length) := by
    simp only [List.length_append,RegisteredScanGatePacketMachine.header,List.length_cons,List.length_nil]
    omega
  have hs := Nat.pow_le_pow_left harg 2
  refine ⟨putIO last none,?_⟩
  have hb : 10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2+
      1000*(1+(RegisteredScanGateRecord.bits g++RegisteredScanGatePacketMachine.header++tail).length)^2 ≤
      1000000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2 := by nlinarith
  simpa only [List.append_assoc,actionBank] using h.mono hb

theorem measure_complete (wire : ℕ) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.measure .start),v,readerOnly (RegisteredScanMeasureMachine.header++natBits wire++tail)⟩
      ⟨none,last,replyOnly ([true,false]++RegisteredScanMeasureMachine.response wire tail).reverse⟩
      (10000000*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨last,hM⟩ := measure_call wire tail v
  have hA := action_adapter .measure (RegisteredScanMeasureMachine.response wire tail) last
  have h := hM.trans hA
  have harg : 1+(RegisteredScanMeasureMachine.response wire tail).length ≤
      16*(1+(natBits wire).length+tail.length) := by
    simp only [RegisteredScanMeasureMachine.response,RegisteredScanMeasureMachine.tag_bits,
      List.length_append,List.length_cons,List.length_nil]
    omega
  have hs := Nat.pow_le_pow_left harg 2
  refine ⟨putIO last none,?_⟩
  have hb : 1000000*(1+(natBits wire).length+tail.length)^2+
      1000*(1+(RegisteredScanMeasureMachine.response wire tail).length)^2 ≤
      10000000*(1+(natBits wire).length+tail.length)^2 := by nlinarith
  simpa only [actionBank] using h.mono hb

/-- The same program chooses the gate branch from actual tape cells,
restores every inspected cell, and returns the mode-framed gate event. -/
theorem gate_transaction (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly
        (RegisteredScanGatePacketMachine.header++RegisteredScanGateRecord.bits g++tail)⟩
      ⟨none,last,replyOnly ([true,false]++RegisteredScanGateRecord.bits g++
        RegisteredScanGatePacketMachine.header++tail).reverse⟩
      (2000000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) := by
  let kind : ProbeKind := .gate ⟨RegisteredScanGateRecord.tag g,RegisteredScanGateRecord.tag_lt_five g⟩
  let rest := natBits (RegisteredScanGateRecord.first g)++
    (RegisteredScanGateRecord.second g).toList.flatMap natBits++tail
  obtain ⟨v₁,hP⟩ := RegisteredScanDispatcherPrefix.complete kind rest v
  have hP' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly
        (RegisteredScanGatePacketMachine.header++RegisteredScanGateRecord.bits g++tail)⟩
      ⟨some (.gate .header),v₁,readerOnly
        (RegisteredScanGatePacketMachine.header++RegisteredScanGateRecord.bits g++tail)⟩
      (10000*(1+rest.length)^2) := by
    simpa only [kind,rest,probePrefix,routeOf,calleeEntry,RegisteredScanGateRecord.bits,
      RegisteredScanGatePacketMachine.header,List.append_assoc] using hP
  obtain ⟨last,hG⟩ := gate_complete g tail v₁
  have hrest : 1+rest.length ≤ 1+(RegisteredScanGateRecord.bits g).length+tail.length := by
    simp only [rest,RegisteredScanGateRecord.bits,List.length_append]
    omega
  have hs := Nat.pow_le_pow_left hrest 2
  have hb : 10000*(1+rest.length)^2+
      1000000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2 ≤
      2000000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2 := by nlinarith
  exact ⟨last,(hP'.trans hG).mono hb⟩

/-- Measurement requests use the very same tape-selected dispatcher program
as gate requests. This emits a request; it performs no quantum measurement. -/
theorem measure_transaction (wire : ℕ) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (RegisteredScanMeasureMachine.header++natBits wire++tail)⟩
      ⟨none,last,replyOnly ([true,false]++RegisteredScanMeasureMachine.response wire tail).reverse⟩
      (20000000*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨v₁,hP⟩ := RegisteredScanDispatcherPrefix.complete .measure (natBits wire++tail) v
  have hP' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (RegisteredScanMeasureMachine.header++natBits wire++tail)⟩
      ⟨some (.measure .start),v₁,readerOnly (RegisteredScanMeasureMachine.header++natBits wire++tail)⟩
      (10000*(1+(natBits wire).length+tail.length)^2) := by
    simpa only [probePrefix,routeOf,calleeEntry,RegisteredScanMeasureMachine.header,
      List.append_assoc,List.length_append,Nat.add_assoc] using hP
  obtain ⟨last,hM⟩ := measure_complete wire tail v₁
  have hb : 10000*(1+(natBits wire).length+tail.length)^2+
      10000000*(1+(natBits wire).length+tail.length)^2 ≤
      20000000*(1+(natBits wire).length+tail.length)^2 := by omega
  exact ⟨last,(hP'.trans hM).mono hb⟩

def trivialProbeKind : RegisteredScanTrivialMachine.Kind → ProbeKind
  | .emptyWord => .emptyWord | .emptyErase => .emptyErase
  | .zeroRepeat => .zeroRepeat | .finish => .finish

theorem trivial_transaction (kind : RegisteredScanTrivialMachine.Kind) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (RegisteredScanTrivialMachine.prefixBits kind++tail)⟩
      ⟨none,last,replyOnly (RegisteredScanTrivialMachine.replyBits kind tail).reverse⟩
      (30000*(1+tail.length)^2) := by
  obtain ⟨v₁,hP⟩ := RegisteredScanDispatcherPrefix.complete (trivialProbeKind kind) tail v
  have hP' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (RegisteredScanTrivialMachine.prefixBits kind++tail)⟩
      ⟨some (.trivial .start),v₁,readerOnly (RegisteredScanTrivialMachine.prefixBits kind++tail)⟩
      (10000*(1+tail.length)^2) := by
    cases kind <;> simpa only [trivialProbeKind,probePrefix,routeOf,calleeEntry,
      RegisteredScanTrivialMachine.prefixBits] using hP
  have hT := trivial_call kind tail v₁
  exact ⟨putIO v₁ none,(hP'.trans hT).mono (by omega)⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherActions

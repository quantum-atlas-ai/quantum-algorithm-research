import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcher
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A finite parent program repeatedly executes the same paid dispatcher.
Its reply mode is read from tape. Silent replies return to the dispatcher;
the first action or finish reply is restored in full and returned. No
quantum action, measured outcome or caller-side mode decoder is supplied. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopMachine
set_option autoImplicit false
open Turing
namespace C
export RegisteredScanDispatcherCore (Slot Local readerOnly replyOnly getIO putIO
  getIO_put putIO_put putIO_get)
end C
abbrev Slot := C.Slot
abbrev Local := C.Local
abbrev readerOnly := C.readerOnly
abbrev replyOnly := C.replyOnly

inductive Label where
  | tick (l : RegisteredScanDispatcherCore.Label)
  | modeTransfer (l : Fin 1) | readMode | emitTransfer (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.tick .probe⟩

def modeCode : Fin 2 → Slot | 0 => .reply | _ => .bank .reader
def emitCode : Fin 2 → Slot | 0 => .bank .reader | _ => .reply

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .tick l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.tick (.modeTransfer 0) id (fun _ v => v)
      (RegisteredScanDispatcherCore.program l)
  | .modeTransfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt modeCode Label.modeTransfer .readMode C.getIO C.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .readMode => .pop (.bank .reader) C.putIO
      (.branch (fun v => (C.getIO v).getD false)
        (.pop (.bank .reader) C.putIO
          (.push .reply (fun _ => true)
            (.push .reply (fun v => (C.getIO v).getD false)
              (.goto (fun _ => .emitTransfer 0)))))
        (.goto (fun _ => .tick .probe)))
  | .emitTransfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emitTransfer .done C.getIO C.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

/-- The two active banks at a mode boundary; every other bank is empty. -/
def store (reader reply : Bits) : Slot → Bits
  | .bank .reader => reader | .reply => reply | _ => []
theorem store_reader (reader reply : Bits) : store reader reply (.bank .reader)=reader := rfl
theorem store_reply (reader reply : Bits) : store reader reply .reply=reply := rfl
theorem store_update_reader (reader reply bits : Bits) :
    Function.update (store reader reply) (.bank .reader) bits=store bits reply := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem store_update_reply (reader reply bits : Bits) :
    Function.update (store reader reply) .reply bits=store reader bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem store_readerOnly (bits : Bits) : store bits []=readerOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem store_replyOnly (bits : Bits) : store [] bits=replyOnly bits := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

def modeFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 1) (S 0)
theorem modeFrame_at (S : Fin 2 → Bits) (k : Fin 2) : modeFrame S (modeCode k)=S k := by
  fin_cases k <;> rfl
theorem modeFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    modeFrame (Function.update S k bits)=Function.update (modeFrame S) (modeCode k) bits := by
  funext j; fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem modeFrame_pair (a d : Bits) : modeFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store d a := rfl

def emitFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 0) (S 1)
theorem emitFrame_at (S : Fin 2 → Bits) (k : Fin 2) : emitFrame S (emitCode k)=S k := by
  fin_cases k <;> rfl
theorem emitFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    emitFrame (Function.update S k bits)=Function.update (emitFrame S) (emitCode k) bits := by
  funext j; fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem emitFrame_pair (a d : Bits) : emitFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store a d := rfl

/-- The entire already-proved transaction executes inside this parent,
including its own finite prefix probe, branch, cleanup and output receipt. -/
theorem tick_call {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {n steps : ℕ} {ts : List (RegisteredScanController.Task N)}
    (hex : RegisteredScanController.Execution W ws V steps
      (RegisteredScanController.initial n) (.running ts)) (v : Local) :
    let pair := RegisteredScanController.tickResult (RegisteredScanController.tick W ws V ts)
    let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.tick .probe),v,readerOnly (RegisteredScanConfiguredGate.envelope W ws V (.running ts))⟩
      ⟨some (.modeTransfer 0),last,replyOnly (RegisteredScanDispatcher.reply W ws V pair.1 pair.2).reverse⟩
      (2000000000*D^3) ∧
      (RegisteredScanDispatcher.reply W ws V pair.1 pair.2).length ≤ 32*D := by
  dsimp only
  obtain ⟨last,⟨ticks,hr,hc⟩,hsize⟩ := RegisteredScanDispatcher.complete W ws V hex v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.tick (.modeTransfer 0) id (fun _ w => w)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanDispatcherCore.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,id_eq] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩,hsize⟩

theorem mode_transfer_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.modeTransfer 0),v,replyOnly bits⟩
      ⟨some .readMode,C.putIO v none,readerOnly bits.reverse⟩
      (bits.length*(2*bits.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution modeCode Label.modeTransfer .readMode C.getIO C.putIO
    modeFrame modeFrame_at modeFrame_update C.getIO_put C.putIO_put
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (bits.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (C.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    C.putIO_get,modeFrame_pair,List.append_nil,store_readerOnly,store_replyOnly] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

/-- The silent mode cell is genuinely consumed; its remaining envelope is
already in the reader's forward order for the next transaction. -/
theorem read_silent_call (envelope : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .readMode,v,readerOnly (false::envelope)⟩
      ⟨some (.tick .probe),C.putIO v (some false),readerOnly envelope⟩
      (2*envelope.length+4) := by
  rw [← store_readerOnly,← store_readerOnly]
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,C.getIO,C.putIO,
      store_reader,store_update_reader]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,C.getIO,C.putIO,
      store_reader,store_update_reader]
    omega

/-- Both non-silent mode cells are read from the actual reply. The second
one survives in finite local control only until it is genuinely pushed back. -/
theorem read_stop_call (bit : Bool) (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .readMode,v,readerOnly (true::bit::payload)⟩
      ⟨some (.emitTransfer 0),C.putIO v (some bit),store payload [bit,true]⟩
      (4*payload.length+17) := by
  rw [← store_readerOnly]
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,C.getIO,C.putIO,
      store_reader,store_reply,store_update_reader,store_update_reply]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,C.getIO,C.putIO,
      store_reader,store_reply,store_update_reader,store_update_reply]
    omega

theorem emit_transfer_call (payload seed : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.emitTransfer 0),v,store payload seed⟩
      ⟨some .done,C.putIO v none,replyOnly (payload.reverse++seed)⟩
      (payload.length*(2*(payload.length+seed.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution emitCode Label.emitTransfer .done C.getIO C.putIO
    emitFrame emitFrame_at emitFrame_update C.getIO_put C.putIO_put
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (payload.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run payload seed (C.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    C.putIO_get,emitFrame_pair,store_replyOnly] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,replyOnly out⟩
      ⟨none,v,replyOnly out⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem silent_return (envelope : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.modeTransfer 0),v,replyOnly (false::envelope).reverse⟩
      ⟨some (.tick .probe),last,readerOnly envelope⟩
      (100*(1+envelope.length)^2) := by
  have hT := mode_transfer_call (false::envelope).reverse v
  simp only [List.reverse_reverse,List.length_reverse,List.length_cons] at hT
  have hR := read_silent_call envelope (C.putIO v none)
  rw [C.putIO_put] at hR
  have h := hT.trans hR
  have hsq : 1 ≤ (1+envelope.length)^2 := Nat.one_le_pow 2 _ (by omega)
  have hlin : 1+envelope.length ≤ (1+envelope.length)^2 := Nat.le_pow (by decide)
  have hb : (envelope.length+1)*(2*(envelope.length+1)+5)+3+
      (2*envelope.length+4) ≤ 100*(1+envelope.length)^2 := by nlinarith
  exact ⟨C.putIO v (some false),h.mono hb⟩

theorem stop_return (bit : Bool) (payload : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.modeTransfer 0),v,replyOnly (true::bit::payload).reverse⟩
      ⟨none,last,replyOnly (true::bit::payload).reverse⟩
      (100*(1+payload.length)^2) := by
  have hT := mode_transfer_call (true::bit::payload).reverse v
  simp only [List.reverse_reverse,List.length_reverse,List.length_cons] at hT
  have hR := read_stop_call bit payload (C.putIO v none)
  rw [C.putIO_put] at hR
  have hE := emit_transfer_call payload [bit,true] (C.putIO v (some bit))
  rw [C.putIO_put] at hE
  have hD := done_call (payload.reverse++[bit,true]) (C.putIO v none)
  have h := ((hT.trans hR).trans hE).trans hD
  have hsq : 1 ≤ (1+payload.length)^2 := Nat.one_le_pow 2 _ (by omega)
  have hlin : 1+payload.length ≤ (1+payload.length)^2 := Nat.le_pow (by decide)
  have hb : (payload.length+1+1)*(2*(payload.length+1+1)+5)+3+
      (4*payload.length+17)+
      (payload.length*(2*(payload.length+[bit,true].length)+5)+3)+1 ≤
      100*(1+payload.length)^2 := by
    simp only [List.length_cons,List.length_nil]
    nlinarith
  refine ⟨C.putIO v none,?_⟩
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h.mono hb

theorem init_eq (input : Bits) :
    (TM2.init (.bank .reader : Slot) input : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some (.tick .probe),default,readerOnly input⟩ := rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopMachine

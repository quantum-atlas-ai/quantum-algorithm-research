import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatCopy
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A measurement-request packet transducer. The wire is read from tape and
copied to the classical event and pending state. This machine performs no
quantum measurement and receives no feedback. Canonical inputs alone are
specified; malformed headers and wire bounds are not validated here. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasureMachine
set_option autoImplicit false
open Turing
namespace Nat
export RegisteredScanConfiguredNatCopy (Slot Local getIO putIO putIO_getIO)
end Nat
abbrev Slot := Nat.Slot
abbrev Local := Nat.Local

def header : Bits := [false,true,true,false,true]
def response (wire : ℕ) (tail : Bits) : Bits :=
  natBits 5++natBits wire++[true,false]++natBits wire++[true,true,false]++tail

inductive Move where | tail | pending | event deriving DecidableEq,Fintype
inductive Label where
  | start | copy (l : RegisteredScanConfiguredNatCopy.Label) | drain (l : Fin 1)
  | prefix | move (job : Move) (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start⟩

def popBits : ℕ → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | 0,q => q
  | n+1,q => .pop .reader (fun v _ => v) (popBits n q)
def pushBits (bank : Slot) : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [],q => q
  | b::bs,q => .push bank (fun _ => b) (pushBits bank bs q)
def drainCode (_ : Fin 1) : Slot := .value
def moveCode : Move → Fin 2 → Slot
  | .tail,0 => .reader | .tail,_ => .tasks
  | .pending,0 => .tasks | .pending,_ => .output
  | .event,0 => .output | .event,_ => .cfg
def moveNext : Move → Label
  | .tail => .move .pending 0 | .pending => .move .event 0 | .event => .done

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => popBits 5 (pushBits .cfg (natBits 5) (pushBits .tasks [true,false]
      (.goto (fun _ => .copy (.read (.read .unary))))))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.copy (.drain 0) id (fun _ v => v)
      (RegisteredScanConfiguredNatCopy.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode Label.drain .prefix Nat.getIO Nat.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .prefix => pushBits .tasks [true,true,false] (.goto (fun _ => .move .tail 0))
  | .move job l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (moveCode job) (Label.move job) (moveNext job)
      Nat.getIO Nat.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

/-- The raw result lives in cfg. All other banks, including output, clear. -/
def store (reader value cfg tasks output : Bits) : Slot → Bits
  | .reader => reader | .value => value | .cfg => cfg | .tasks => tasks | .output => output | _ => []

theorem native_store (reader value cfg tasks : Bits) :
    RegisteredScanConfiguredNatCopy.store reader value cfg tasks []=store reader value cfg tasks [] := by
  funext k; cases k <;> rfl
theorem store_reader (reader value cfg tasks output : Bits) : store reader value cfg tasks output .reader=reader := rfl
theorem store_cfg (reader value cfg tasks output : Bits) : store reader value cfg tasks output .cfg=cfg := rfl
theorem store_tasks (reader value cfg tasks output : Bits) : store reader value cfg tasks output .tasks=tasks := rfl
theorem store_update_reader (reader value cfg tasks output bs : Bits) :
    Function.update (store reader value cfg tasks output) .reader bs=store bs value cfg tasks output := by
  funext k; cases k <;> rfl
theorem store_update_cfg (reader value cfg tasks output bs : Bits) :
    Function.update (store reader value cfg tasks output) .cfg bs=store reader value bs tasks output := by
  funext k; cases k <;> rfl
theorem store_update_tasks (reader value cfg tasks output bs : Bits) :
    Function.update (store reader value cfg tasks output) .tasks bs=store reader value cfg bs output := by
  funext k; cases k <;> rfl

def drainFrame (reader cfg tasks output : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  store reader (S 0) cfg tasks output
theorem drain_at (reader cfg tasks output : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader cfg tasks output S (drainCode k)=S k := by fin_cases k; rfl
theorem drain_update (reader cfg tasks output : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    drainFrame reader cfg tasks output (Function.update S k bs)=
      Function.update (drainFrame reader cfg tasks output S) (drainCode k) bs := by
  funext j; fin_cases k; cases j <;> rfl
theorem drain_single (reader cfg tasks output value : Bits) :
    drainFrame reader cfg tasks output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack value)=store reader value cfg tasks output := by
  funext k; cases k <;> rfl

def moveStore : Move → Bits → Bits → Bits → Bits → Bits → Bits → Slot → Bits
  | .tail,_,cfg,_,output,a,d => store a [] cfg d output
  | .pending,reader,cfg,_,_,a,d => store reader [] cfg a d
  | .event,reader,_,tasks,_,a,d => store reader [] d tasks a
def moveFrame (job : Move) (reader cfg tasks output : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  moveStore job reader cfg tasks output (S 0) (S 1)
theorem move_at (job : Move) (reader cfg tasks output : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    moveFrame job reader cfg tasks output S (moveCode job k)=S k := by
  cases job <;> fin_cases k <;> rfl
theorem move_update (job : Move) (reader cfg tasks output : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    moveFrame job reader cfg tasks output (Function.update S k bs)=
      Function.update (moveFrame job reader cfg tasks output S) (moveCode job k) bs := by
  funext j; cases job <;> fin_cases k <;> cases j <;> rfl
theorem move_pair (job : Move) (reader cfg tasks output a d : Bits) :
    moveFrame job reader cfg tasks output (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=moveStore job reader cfg tasks output a d := by
  cases job <;> funext k <;> cases k <;> rfl

theorem tag_bits : natBits 5=[true,true,true,false,true,false,true] := rfl

/-- Five real header pops followed by two literal accumulator prefixes. -/
theorem start_call (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .start,v,store (header++payload) [] [] [] []⟩
      ⟨some (.copy (.read (.read .unary))),v,store payload [] (natBits 5).reverse [false,true] []⟩
      (10*payload.length+200) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,popBits,pushBits,TM2.stepAux,header,tag_bits,
      store_reader,store_cfg,store_tasks,store_update_reader,store_update_cfg,store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,popBits,pushBits,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      header,tag_bits,store_reader,store_cfg,store_tasks,store_update_reader,store_update_cfg,store_update_tasks]
    omega

theorem copy_call (wire : ℕ) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy (.read (.read .unary))),v,store (natBits wire++tail) [] cfg tasks []⟩
      ⟨some (.drain 0),last,store tail wire.bits ((natBits wire).reverse++cfg)
        ((natBits wire).reverse++tasks) []⟩
      (1000*(1+(natBits wire).length+tail.length+cfg.length+tasks.length)^2) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredNatCopy.complete wire tail cfg tasks [] v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.copy (.drain 0) id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredNatCopy.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,native_store] at hN hNC hc
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem drain_call (value reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),v,store reader value cfg tasks []⟩
      ⟨some .prefix,Nat.putIO v none,store reader [] cfg tasks []⟩
      (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode Label.drain .prefix Nat.getIO Nat.putIO
    (drainFrame reader cfg tasks []) (drain_at reader cfg tasks []) (drain_update reader cfg tasks [])
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v (value.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Nat.putIO_getIO,drain_single] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem prefix_call (reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .prefix,v,store reader [] cfg tasks []⟩
      ⟨some (.move .tail 0),v,store reader [] cfg ([false,true,true]++tasks) []⟩
      (6*tasks.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushBits,TM2.stepAux,store_tasks,store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushBits,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_tasks,store_update_tasks]
    omega

theorem move_call (job : Move) (reader cfg tasks output a d : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.move job 0),v,moveStore job reader cfg tasks output a d⟩
      ⟨some (moveNext job),Nat.putIO v none,
        moveStore job reader cfg tasks output [] (a.reverse++d)⟩
      (a.length*(2*(a.length+d.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (moveCode job) (Label.move job) (moveNext job)
    Nat.getIO Nat.putIO (moveFrame job reader cfg tasks output)
    (move_at job reader cfg tasks output) (move_update job reader cfg tasks output)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (a.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run a d (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Nat.putIO_getIO,move_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (cfg : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store [] [] cfg [] []⟩
      ⟨none,v,store [] [] cfg [] []⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem move_fee_le (a d D : ℕ) (ha : a ≤ 20*D) (hd : d ≤ 20*D) (hD : 1 ≤ D) :
    a*(2*(a+d)+5)+3 ≤ 2000*D^2 := by
  have hsum : 2*(a+d)+5 ≤ 85*D := by omega
  have hm := Nat.mul_le_mul ha hsum
  nlinarith

/-- Both copies of the wire field and the whole pending suffix are produced
by the same actual run. Only cfg remains, with the reverse raw response. -/
theorem complete_poly (wire : ℕ) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .start,v,store (header++natBits wire++tail) [] [] [] []⟩
      ⟨none,last,store [] [] (response wire tail).reverse [] []⟩
      (1000000*(1+(natBits wire).length+tail.length)^2) := by
  let field := natBits wire
  let event := field.reverse++(natBits 5).reverse
  let pending₀ := field.reverse++[false,true]
  let pending₁ := [false,true,true]++pending₀
  let pending := tail.reverse++pending₁
  let D := 1+field.length+tail.length
  have hS := start_call (field++tail) v
  obtain ⟨v₁,hC⟩ := copy_call wire tail (natBits 5).reverse [false,true] v
  let v₂ := Nat.putIO v₁ none
  let v₃ := Nat.putIO v₂ none
  let v₄ := Nat.putIO v₃ none
  let v₅ := Nat.putIO v₄ none
  have hDr := drain_call wire.bits tail event pending₀ v₁
  have hP := prefix_call tail event pending₀ v₂
  have hT := move_call .tail [] event [] [] tail pending₁ v₂
  have hF := move_call .pending [] event [] [] pending [] v₃
  simp only [List.append_nil] at hF
  have hB := move_call .event [] [] [] [] pending.reverse event v₄
  simp only [List.reverse_reverse] at hB
  have hDone := done_call (pending++event) v₅
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hDsq : D ≤ D^2 := Nat.le_pow (by decide)
  have hsq : 1 ≤ D^2 := Nat.one_le_pow 2 D hD
  have hfield : field.length ≤ D := by dsimp [D]; omega
  have htail : tail.length ≤ D := by dsimp [D]; omega
  have hbits : wire.bits.length ≤ D := by
    have h : wire.bits.length ≤ field.length := by
      dsimp [field]
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
      omega
    omega
  have hbits2 := Nat.pow_le_pow_left hbits 2
  have hstart : 10*(field++tail).length+200 ≤ 1000*D^2 := by
    simp only [List.length_append]
    dsimp [D] at hDsq ⊢
    nlinarith
  have harg : 1+(natBits wire).length+tail.length+(natBits 5).reverse.length+
      [false,true].length ≤ 10*D := by
    rw [tag_bits]
    simp only [List.length_reverse,List.length_cons,List.length_nil]
    dsimp [D,field]
    omega
  have hcopy : 1000*(1+(natBits wire).length+tail.length+(natBits 5).reverse.length+
      [false,true].length)^2 ≤ 100000*D^2 := by
    have h := Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left harg 2)
    nlinarith
  have hdrain : wire.bits.length^2+3*wire.bits.length+3 ≤ 10*D^2 := by nlinarith
  have hsmall : event.length ≤ 20*D ∧ pending₀.length ≤ 20*D ∧
      pending₁.length ≤ 20*D ∧ pending.length ≤ 20*D := by
    dsimp [event,pending₀,pending₁,pending]
    rw [tag_bits]
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    dsimp [D] at hD ⊢
    omega
  have hprefix : 6*pending₀.length+16 ≤ 1000*D^2 := by nlinarith [hsmall.2.1]
  have hTfee := move_fee_le tail.length pending₁.length D (by omega) hsmall.2.2.1 hD
  have hFfee := move_fee_le pending.length 0 D hsmall.2.2.2 (by omega) hD
  have hBfee := move_fee_le pending.reverse.length event.length D
    (by simpa only [List.length_reverse] using hsmall.2.2.2) hsmall.1 hD
  have h := ((((((hS.mono hstart).trans (hC.mono hcopy)).trans (hDr.mono hdrain)).trans
    (hP.mono hprefix)).trans (hT.mono hTfee)).trans (hF.mono hFfee)).trans (hB.mono hBfee)
  have h' := h.trans hDone
  refine ⟨v₅,?_⟩
  have hc : 1000*D^2+100000*D^2+10*D^2+1000*D^2+2000*D^2+2000*D^2+2000*D^2+1 ≤
      1000000*D^2 := by omega
  simpa only [field,event,pending₀,pending₁,pending,D,response,moveStore,moveNext,
    List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.append_nil,List.append_assoc,List.cons_append] using h'.mono hc

theorem init_eq (payload : Bits) :
    (TM2.init (.reader : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some .start,default,store payload [] [] [] []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) .reader payload=store payload [] [] [] [] := by
    funext k; cases k <;> rfl
  exact congrArg (fun S => (⟨some .start,default,S⟩ : TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (out : Bits) : store [] [] out [] []=
    Function.update (fun _ : Slot => []) .cfg out := by
  funext k; cases k <;> rfl

/-- One fixed finite raw machine emits the measurement record followed by
its pending state. The complete suffix and both raw I/O sweeps are charged.
The external caller still has to perform the requested quantum measurement. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ (wire : ℕ) (tail : Bits),
        Runs M (header++natBits wire++tail).reverse (response wire tail)
          (C*(1+(natBits wire).length+tail.length)^2)
          (C*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.reader : Slot) (.cfg : Slot)
  refine ⟨q,M,2000000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro wire tail
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := complete_poly wire tail default
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (.reader : Slot) (header++natBits wire++tail).reverse.reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.cfg : Slot) (response wire tail).reverse⟩ := by
    rw [List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM (header++natBits wire++tail).reverse (response wire tail) ticks last hrun
  let D := 1+(natBits wire).length+tail.length
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hi : 1+(header++natBits wire++tail).reverse.length ≤ 6*D := by
    simp only [List.length_reverse,List.length_append,header,List.length_cons,List.length_nil]
    dsimp [D]
    omega
  have ho : 1+(response wire tail).length ≤ 16*D := by
    simp only [response,tag_bits,List.length_append,List.length_cons,List.length_nil]
    dsimp [D]
    omega
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (.reader : Slot) (header++natBits wire++tail).reverse.reverse) ≤ 1000000*D^2 := by
    rw [List.reverse_reverse,init_eq]
    exact hc
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+(header++natBits wire++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) (header++natBits wire++tail).reverse.reverse)+
      (1+(response wire tail).length)^2 ≤ 2000000*D^2 := by nlinarith
  have hb : C*((1+(header++natBits wire++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) (header++natBits wire++tail).reverse.reverse)+
      (1+(response wire tail).length)^2) ≤ (2000000*C)*D^2 := by
    calc
      _ ≤ C*(2000000*D^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasureMachine

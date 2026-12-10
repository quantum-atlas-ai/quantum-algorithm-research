import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasureMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPendingMachine
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid packet preparation after a measurement outcome bit is available.
The input is forward bit::response. A genuine transfer restores its reading
direction, the delivered event is consumed, and the bit is read from tape.
This does not produce or pay for the physical source of that input bit. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementDelivery
set_option autoImplicit false
open Turing
namespace Pending
export RegisteredScanPendingMachine
  (Slot CommonLocal Local store getCommon putCommon getIO putIO putCommon_get putIO_get
    drainData drainFrame drainFrame_at drainFrame_update drainFrame_first drainFrame_last cleared)
end Pending
abbrev Slot := Pending.Slot
abbrev CommonLocal := Pending.CommonLocal
abbrev Local := Pending.Local
abbrev store := Pending.store
abbrev Drain := RegisteredScanPendingMachine.Drain

def packet (wire : ℕ) (tail : Bits) (bit : Bool) : Bits :=
  ([true,bit,true,false]++natBits wire++[true,true,false]++tail).reverse

inductive Label where
  | transfer (l : Fin 1) | header | copy (l : RegisteredScanConfiguredNatCopy.Label)
  | drain (job : Drain) (l : Fin 1) | emit | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer 0⟩

def transferCode : Fin 2 → Slot | 0 => .reader | _ => .output
def swapCode : Slot → Slot | .reader => .output | .output => .reader | k => k
theorem swap_swap (k : Slot) : swapCode (swapCode k)=k := by cases k <;> rfl
def drainNext : Drain → Label
  | .value => .drain .cfg 0 | .cfg => .drain .tasks 0 | .tasks => .emit
def popTag : ℕ → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | 0,q => q
  | n+1,q => .pop .output (fun v _ => v) (popTag n q)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .header Pending.getIO Pending.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .header => .pop .output (fun v bit => (bit.getD false,v.2))
      (popTag 7 (.goto (fun _ => .copy (.read (.read .unary)))))
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt swapCode Label.copy (.drain .value 0)
      Pending.getCommon Pending.putCommon (RegisteredScanConfiguredNatCopy.program l)
  | .drain job l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (RegisteredScanPendingMachine.drainCode job)
      (Label.drain job) (drainNext job) Pending.getIO Pending.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .emit => .push .output Prod.fst (.push .output (fun _ => true) (.goto (fun _ => .done)))
  | .done => .halt

def transferFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 0) [] [] [] (S 1)
theorem transfer_at (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame S (transferCode k)=S k := by fin_cases k <;> rfl
theorem transfer_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame (Function.update S k bs)=Function.update (transferFrame S) (transferCode k) bs := by
  funext j; fin_cases k <;> cases j <;> rfl
theorem transfer_pair (a d : Bits) : transferFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store a [] [] [] d := by
  funext k; cases k <;> rfl

/-- Only the fixed finite bank names are permuted, with no field copied or
reversed by this definition. The program's real transfers pay the reversals. -/
def swapFrame (S : Slot → Bits) : Slot → Bits := fun k => S (swapCode k)
theorem swap_at (S : Slot → Bits) (k : Slot) : swapFrame S (swapCode k)=S k := by
  simp only [swapFrame,swap_swap]
theorem swap_update (S : Slot → Bits) (k : Slot) (bs : Bits) :
    swapFrame (Function.update S k bs)=Function.update (swapFrame S) (swapCode k) bs := by
  funext j; cases k <;> cases j <;> rfl
theorem swap_store (reader value cfg tasks : Bits) :
    swapFrame (RegisteredScanConfiguredNatCopy.store reader value cfg tasks [])=
      store [] value cfg tasks reader := by funext k; cases k <;> rfl

theorem store_output (reader value cfg tasks output : Bits) : store reader value cfg tasks output .output=output := rfl
theorem store_update_output (reader value cfg tasks output bs : Bits) :
    Function.update (store reader value cfg tasks output) .output bs=store reader value cfg tasks bs := by
  funext k; cases k <;> rfl

theorem transfer_call (input : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,store input [] [] [] []⟩
      ⟨some .header,Pending.putIO v none,store [] [] [] [] input.reverse⟩
      (input.length*(2*input.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution transferCode Label.transfer .header Pending.getIO Pending.putIO
    transferFrame transfer_at transfer_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (input.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input [] (Pending.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Pending.putIO_get,transfer_pair,List.append_nil] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

/-- The supplied bit overwrites even an opposite finite local bit. -/
theorem header_call (bit : Bool) (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .header,v,store [] [] [] [] (bit::(natBits 5++payload))⟩
      ⟨some (.copy (.read (.read .unary))),(bit,v.2),store [] [] [] [] payload⟩
      (16*payload.length+100) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,popTag,TM2.stepAux,RegisteredScanMeasureMachine.tag_bits,
      store_output,store_update_output]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,popTag,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      RegisteredScanMeasureMachine.tag_bits,store_output,store_update_output]
    omega

def copyLast (wire : ℕ) (v : Local) : Local :=
  (v.1,RegisteredScanConfiguredNatCopy.putIO (RegisteredScanConfiguredNatCopy.readLast wire v.2) none)

theorem copy_call (wire : ℕ) (suffix : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy (.read (.read .unary))),v,store [] [] [] [] (natBits wire++suffix)⟩
      ⟨some (.drain .value 0),copyLast wire v,
        store [] wire.bits (natBits wire).reverse (natBits wire).reverse suffix⟩
      (1000*(1+(natBits wire).length+suffix.length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := RegisteredScanConfiguredNatCopy.complete_exact wire suffix [] [] [] v.2
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution swapCode Label.copy (.drain .value 0)
    Pending.getCommon Pending.putCommon swapFrame swap_at swap_update
    (fun _ _ => rfl) (fun _ _ _ => rfl) RegisteredScanConfiguredNatCopy.program program (fun _ => rfl)
    v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    swap_store,List.append_nil,List.length_nil,Nat.add_zero] at hN hNC hc
  exact ⟨ticks,hN,hNC.trans_le hc⟩

theorem drain_call (job : Drain) (r value cfg tasks output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain job 0),v,store r value cfg tasks output⟩
      ⟨some (drainNext job),Pending.putIO v none,Pending.cleared job r value cfg tasks output⟩
      ((Pending.drainData job value cfg tasks).length^2+
        3*(Pending.drainData job value cfg tasks).length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (RegisteredScanPendingMachine.drainCode job)
    (Label.drain job) (drainNext job) Pending.getIO Pending.putIO
    (Pending.drainFrame job r value cfg tasks output)
    (Pending.drainFrame_at job r value cfg tasks output)
    (Pending.drainFrame_update job r value cfg tasks output)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v ((Pending.drainData job value cfg tasks).length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (Pending.drainData job value cfg tasks) (Pending.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Pending.putIO_get,Pending.drainFrame_first,Pending.drainFrame_last] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem emit_call (bit : Bool) (suffix : Bits) (v : CommonLocal) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .emit,(bit,v),store [] [] [] [] suffix⟩
      ⟨some .done,(bit,v),store [] [] [] [] (true::bit::suffix)⟩
      (4*suffix.length+9) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,store_output,store_update_output]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_output,store_update_output]
    omega

theorem done_call (output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store [] [] [] [] output⟩
      ⟨none,v,store [] [] [] [] output⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

/-- The actual input bit is read, the delivered measurement event is
discarded, and the complete canonical pending suffix is repackaged. -/
theorem complete_poly (wire : ℕ) (tail : Bits) (bit : Bool) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0),v,
        store (bit::RegisteredScanMeasureMachine.response wire tail).reverse [] [] [] []⟩
      ⟨none,last,store [] [] [] [] (packet wire tail bit).reverse⟩
      (1000000*(1+(natBits wire).length+tail.length)^2) := by
  let field := natBits wire
  let suffix := [true,false]++field++[true,true,false]++tail
  let input := bit::RegisteredScanMeasureMachine.response wire tail
  let D := 1+field.length+tail.length
  let v₀ := Pending.putIO v none
  let v₁ : Local := (bit,v₀.2)
  let v₂ := copyLast wire v₁
  let v₃ := Pending.putIO v₂ none
  let v₄ := Pending.putIO v₃ none
  let v₅ := Pending.putIO v₄ none
  have hT : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0),v,store input.reverse [] [] [] []⟩
      ⟨some .header,v₀,store [] [] [] [] input⟩
      (input.length*(2*input.length+5)+3) := by
    simpa only [List.reverse_reverse,List.length_reverse] using transfer_call input.reverse v
  have hH := header_call bit (field++suffix) v₀
  have hbytes : input=bit::(natBits 5++(field++suffix)) := by
    simp only [input,RegisteredScanMeasureMachine.response,field,suffix,List.append_assoc]
  rw [← hbytes] at hH
  have hC := copy_call wire suffix v₁
  have hV := drain_call .value [] wire.bits field.reverse field.reverse suffix v₂
  have hF := drain_call .cfg [] [] field.reverse field.reverse suffix v₃
  have hS := drain_call .tasks [] [] [] field.reverse suffix v₄
  have hE := emit_call bit suffix v₅.2
  have hDone := done_call (true::bit::suffix) v₅
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hDsq : D ≤ D^2 := Nat.le_pow (by decide)
  have hsq : 1 ≤ D^2 := Nat.one_le_pow 2 D hD
  have hf : field.length ≤ D := by dsimp [D]; omega
  have ht : tail.length ≤ D := by dsimp [D]; omega
  have hr : wire.bits.length ≤ D := by
    have h : wire.bits.length ≤ field.length := by
      dsimp [field]
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
      omega
    omega
  have hinput : input.length ≤ 13*D := by
    dsimp [input,RegisteredScanMeasureMachine.response]
    rw [RegisteredScanMeasureMachine.tag_bits]
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [D,field]
    omega
  have hprod := Nat.mul_le_mul hinput (show 2*input.length+5 ≤ 31*D by omega)
  have hTcost : input.length*(2*input.length+5)+3 ≤ 1000*D^2 := by nlinarith
  have hheader : 16*(field++suffix).length+100 ≤ 1000*D^2 := by
    dsimp [suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [D] at hDsq ⊢
    nlinarith
  have harg : 1+(natBits wire).length+suffix.length ≤ 6*D := by
    dsimp [suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [D,field]
    omega
  have hCcost : 1000*(1+(natBits wire).length+suffix.length)^2 ≤ 36000*D^2 := by
    have h := Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left harg 2)
    nlinarith
  have hr2 := Nat.pow_le_pow_left hr 2
  have hf2 := Nat.pow_le_pow_left hf 2
  have hVcost : wire.bits.length^2+3*wire.bits.length+3 ≤ 10*D^2 := by nlinarith
  have hFcost : field.length^2+3*field.length+3 ≤ 10*D^2 := by nlinarith
  have hsuffix : suffix.length ≤ 5*D := by
    dsimp [suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [D]
    omega
  have hEcost : 4*suffix.length+9 ≤ 100*D^2 := by nlinarith
  have hV' := hV.mono hVcost
  have hF' := hF.mono (by simpa only [RegisteredScanPendingMachine.drainData,List.length_reverse] using hFcost)
  have hS' := hS.mono (by simpa only [RegisteredScanPendingMachine.drainData,List.length_reverse] using hFcost)
  have h := ((((((hT.mono hTcost).trans (hH.mono hheader)).trans (hC.mono hCcost)).trans hV').trans hF').trans hS').trans (hE.mono hEcost)
  have h' := h.trans hDone
  refine ⟨v₅,?_⟩
  have hc : 1000*D^2+1000*D^2+36000*D^2+10*D^2+10*D^2+10*D^2+100*D^2+1 ≤
      1000000*D^2 := by omega
  simpa only [input,RegisteredScanMeasureMachine.response,field,suffix,D,packet,
    RegisteredScanPendingMachine.cleared,drainNext,List.reverse_reverse,List.cons_append,
    List.append_assoc]
    using h'.mono hc

theorem init_eq (payload : Bits) :
    (TM2.init (.reader : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some (.transfer 0),default,store payload [] [] [] []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) .reader payload=store payload [] [] [] [] := by
    funext k; cases k <;> rfl
  exact congrArg (fun S => (⟨some (.transfer 0),default,S⟩ : TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (output : Bits) : store [] [] [] [] output=
    Function.update (fun _ : Slot => []) .output output := by
  funext k; cases k <;> rfl

/-- A single finite raw machine handles every wire, suffix and supplied bit.
The input is forward bit::measurement-response, not a caller-reversed packet.
All event consumption, reversal, output-prefix construction and I/O are paid.
Producing or writing the physical outcome cell is outside this theorem. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ (wire : ℕ) (tail : Bits) (bit : Bool),
        Runs M (bit::RegisteredScanMeasureMachine.response wire tail) (packet wire tail bit)
          (C*(1+(natBits wire).length+tail.length)^2)
          (C*(1+(natBits wire).length+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.reader : Slot) (.output : Slot)
  refine ⟨q,M,2000000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro wire tail bit
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := complete_poly wire tail bit default
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (.reader : Slot) (bit::RegisteredScanMeasureMachine.response wire tail).reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.output : Slot) (packet wire tail bit).reverse⟩ := by
    rw [init_eq,← output_eq]
    exact hr
  have hraw := hM (bit::RegisteredScanMeasureMachine.response wire tail) (packet wire tail bit) ticks last hrun
  let D := 1+(natBits wire).length+tail.length
  have hi : 1+(bit::RegisteredScanMeasureMachine.response wire tail).length ≤ 14*D := by
    simp only [RegisteredScanMeasureMachine.response,RegisteredScanMeasureMachine.tag_bits,
      List.length_append,List.length_cons,List.length_nil]
    dsimp [D]
    omega
  have ho : 1+(packet wire tail bit).length ≤ 8*D := by
    simp only [packet,List.length_reverse,List.length_append,List.length_cons,List.length_nil]
    dsimp [D]
    omega
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (.reader : Slot) (bit::RegisteredScanMeasureMachine.response wire tail).reverse) ≤ 1000000*D^2 := by
    rw [init_eq]
    exact hc
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+(bit::RegisteredScanMeasureMachine.response wire tail).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) (bit::RegisteredScanMeasureMachine.response wire tail).reverse)+
      (1+(packet wire tail bit).length)^2 ≤ 2000000*D^2 := by nlinarith
  have hb : C*((1+(bit::RegisteredScanMeasureMachine.response wire tail).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) (bit::RegisteredScanMeasureMachine.response wire tail).reverse)+
      (1+(packet wire tail bit).length)^2) ≤ (2000000*C)*D^2 := by
    calc
      _ ≤ C*(2000000*D^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementDelivery

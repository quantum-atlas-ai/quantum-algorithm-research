import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecordCost
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Consumption of an already delivered native gate event. A real stack
transfer reverses the raw response representation before parsing, and a real
drain removes the delivered record. This machine does not execute that gate,
validate every malformed response, or implement the whole controller. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateResponseMachine
set_option autoImplicit false
set_option maxHeartbeats 500000
open Turing
namespace Native
export RegisteredScanGateRecordMachine (Slot Local Label store program getIO putIO putIO_getIO)
end Native
abbrev Slot := Native.Slot
abbrev Local := Native.Local

inductive Label where
  | transferInput (l : Fin 1) | prefix (l : Native.Label) | drain (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transferInput 0⟩

def store (input reader out : Bits) : Slot → Bits
  | .markers => input | .reader => reader | .output => out | _ => []
def transferCode : Fin 2 → Slot | 0 => .markers | _ => .reader
def transferFrame (S : Fin 2 → Bits) : Slot → Bits := store (S 0) (S 1) []
def drainCode (_ : Fin 1) : Slot := .output
def drainFrame (reader : Bits) (S : Fin 1 → Bits) : Slot → Bits := Native.store reader [] [] (S 0)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .transferInput l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transferInput
      (.prefix (.read .tagReady (.read .unary))) Native.getIO Native.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .prefix l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.prefix (.drain 0) id (fun _ v => v) (Native.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode Label.drain .done Native.getIO Native.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .halt

theorem store_empty_input (reader out : Bits) : store [] reader out=Native.store reader [] [] out := by
  funext k
  cases k <;> rfl
theorem transferFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame S (transferCode k)=S k := by fin_cases k <;> rfl
theorem transferFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame (Function.update S k bs)=Function.update (transferFrame S) (transferCode k) bs := by
  funext j
  fin_cases k <;> cases j <;> rfl
theorem transferFrame_pair (a d : Bits) : transferFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store a d [] := by
  funext k
  cases k <;> rfl
theorem drainFrame_at (reader : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader S (drainCode k)=S k := by fin_cases k; rfl
theorem drainFrame_update (reader : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    drainFrame reader (Function.update S k bs)=Function.update (drainFrame reader S) (drainCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl
theorem drainFrame_single (reader out : Bits) :
    drainFrame reader (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack out)=Native.store reader [] [] out := by
  funext k
  cases k <;> rfl

/-- Raw input is first physically moved off the markers bank, reversing its
stack order and clearing the original bank. -/
theorem transfer_call (input : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transferInput 0),v,store input [] []⟩
      ⟨some (.prefix (.read .tagReady (.read .unary))),Native.putIO v none,
        Native.store input.reverse [] [] []⟩
      (input.length*(2*input.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution transferCode Label.transferInput
    (.prefix (.read .tagReady (.read .unary))) Native.getIO Native.putIO
    transferFrame transferFrame_at transferFrame_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (input.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input [] (Native.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Native.putIO_getIO,transferFrame_pair,List.append_nil,store_empty_input] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

theorem prefix_call (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.prefix (.read .tagReady (.read .unary))),v,
        Native.store (RegisteredScanGateRecord.bits g++tail) [] [] []⟩
      ⟨some (.drain 0),last,Native.store tail [] [] (RegisteredScanGateRecord.bits g).reverse⟩
      (2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,⟨ticks,hr,hc⟩,ht⟩ := RegisteredScanGateRecordCost.prefix_complete_poly g tail [] v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.prefix (.drain 0) id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Native.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,List.append_nil,List.length_nil,Nat.add_zero] at hN hNC hc
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩,ht⟩

/-- The delivered event tape is actually consumed, not ignored by a decoder. -/
theorem drain_call (reader out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0),v,Native.store reader [] [] out⟩
      ⟨some .done,Native.putIO v none,Native.store reader [] [] []⟩
      (out.length^2+3*out.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode Label.drain .done Native.getIO Native.putIO
    (drainFrame reader) (drainFrame_at reader) (drainFrame_update reader)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v (out.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run out (Native.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Native.putIO_getIO,drainFrame_single] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]

theorem done_call (reader : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,Native.store reader [] [] []⟩
      ⟨none,v,Native.store reader [] [] []⟩ 1 := by
  exact ⟨1,rfl,Nat.le_refl _⟩

def packetBudget (g : FiniteGateCode) (tail : Bits) : ℕ :=
  (RegisteredScanGateRecord.bits g++tail).length*(2*(RegisteredScanGateRecord.bits g++tail).length+5)+3+
  2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2+
  ((RegisteredScanGateRecord.bits g).length^2+3*(RegisteredScanGateRecord.bits g).length+3)+1

theorem packet_complete_exact (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transferInput 0),v,store (RegisteredScanGateRecord.bits g++tail).reverse [] []⟩
      ⟨none,last,Native.store tail [] [] []⟩ (packetBudget g tail) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g := by
  have h0 := transfer_call (RegisteredScanGateRecord.bits g++tail).reverse v
  simp only [List.reverse_reverse,List.length_reverse] at h0
  obtain ⟨last,h1,ht⟩ := prefix_call g tail (Native.putIO v none)
  have h2 := drain_call tail (RegisteredScanGateRecord.bits g).reverse last
  have h3 := done_call tail (Native.putIO last none)
  refine ⟨Native.putIO last none,?_,ht⟩
  simpa only [packetBudget,List.length_reverse] using ((h0.trans h1).trans h2).trans h3

theorem packetBudget_le (g : FiniteGateCode) (tail : Bits) :
    packetBudget g tail ≤ 10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2 := by
  let r := (RegisteredScanGateRecord.bits g).length
  let t := tail.length
  let D := 1+r+t
  have hr : r ≤ D := by omega
  have hrt : r+t ≤ D := by omega
  have hD : 1 ≤ D := by omega
  have hs : D ≤ D^2 := by nlinarith
  have hr2 := Nat.pow_le_pow_left hr 2
  have hrt2 := Nat.pow_le_pow_left hrt 2
  change packetBudget g tail ≤ 10000*D^2
  unfold packetBudget
  simp only [List.length_append]
  change (r+t)*(2*(r+t)+5)+3+2000*D^2+(r^2+3*r+3)+1 ≤ 10000*D^2
  nlinarith

theorem packet_complete (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transferInput 0),v,store (RegisteredScanGateRecord.bits g++tail).reverse [] []⟩
      ⟨none,last,Native.store tail [] [] []⟩
      (10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,he,ht⟩ := packet_complete_exact g tail v
  exact ⟨last,he.mono (packetBudget_le g tail),ht⟩

theorem init_eq (input : Bits) :
    (TM2.init (.markers : Slot) input : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some (.transferInput 0),default,store input [] []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) .markers input=store input [] [] := by
    funext k
    cases k <;> rfl
  exact congrArg (fun S => (⟨some (.transferInput 0),default,S⟩ :
    TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (tail : Bits) : Native.store tail [] [] []=
    Function.update (fun _ : Slot => []) .reader tail := by
  funext k
  cases k <;> rfl

/-- One fixed raw TM0 consumes a forward response and emits the reversed next
request. The external caller must already have delivered the gate event. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (g : FiniteGateCode) (tail : Bits), Runs M
        (RegisteredScanGateRecord.bits g++tail) tail.reverse
        (C*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2)
        (C*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.markers : Slot) (.reader : Slot)
  refine ⟨q,M,20000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro g tail
  obtain ⟨last,⟨ticks,hr,hc⟩,_⟩ := packet_complete g tail default
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (.markers : Slot) (RegisteredScanGateRecord.bits g++tail).reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.reader : Slot) tail.reverse.reverse⟩ := by
    rw [List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM (RegisteredScanGateRecord.bits g++tail) tail.reverse ticks last hrun
  let D := 1+(RegisteredScanGateRecord.bits g).length+tail.length
  have hi : (1+(RegisteredScanGateRecord.bits g++tail).length)^2=D^2 := by
    simp only [D,List.length_append,Nat.add_assoc]
  have holen : 1+tail.reverse.length ≤ D := by
    simp only [List.length_reverse]
    dsimp only [D]
    omega
  have ho := Nat.pow_le_pow_left holen 2
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (.markers : Slot) (RegisteredScanGateRecord.bits g++tail).reverse) ≤ 10000*D^2 := by
    rw [init_eq]
    exact hc
  have hb : C*((1+(RegisteredScanGateRecord.bits g++tail).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.markers : Slot) (RegisteredScanGateRecord.bits g++tail).reverse)+
      (1+tail.reverse.length)^2) ≤ (20000*C)*D^2 := by
    have hs : (1+(RegisteredScanGateRecord.bits g++tail).length)^2+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
          (TM2.init (.markers : Slot) (RegisteredScanGateRecord.bits g++tail).reverse)+
        (1+tail.reverse.length)^2 ≤ 20000*D^2 := by
      nlinarith
    calc
      _ ≤ C*(20000*D^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateResponseMachine

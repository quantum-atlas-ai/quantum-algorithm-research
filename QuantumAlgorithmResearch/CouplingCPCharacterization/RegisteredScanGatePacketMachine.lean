import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecordCost
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A legal nonempty gate packet, with an explicit reversed raw input.
The three-bit header is consumed on the stated legal input domain; malformed
headers are not claimed to be rejected. This is one gate transaction, not the
empty/measurement/feedback/repeat controller or source-word generator. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGatePacketMachine
set_option autoImplicit false
set_option maxHeartbeats 500000
open Turing
namespace Native
export RegisteredScanGateRecordMachine (Slot Local Label store getIO putIO program putIO_getIO)
end Native
abbrev Slot := Native.Slot
abbrev Local := Native.Local

def header : Bits := [false,true,false]
inductive Label where
  | header | prefix (l : Native.Label) | emit | transfer (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.header⟩

def transferCode : Fin 2 → Slot | 0 => .reader | _ => .output
def transferFrame (S : Fin 2 → Bits) : Slot → Bits := Native.store (S 0) [] [] (S 1)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .header => .pop .reader (fun v _ => v)
      (.pop .reader (fun v _ => v) (.pop .reader (fun v _ => v)
        (.goto (fun _ => .prefix (.read .tagReady (.read .unary))))))
  | .prefix l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.prefix .emit id (fun _ v => v) (Native.program l)
  | .emit => .push .output (fun _ => false) (.push .output (fun _ => true)
      (.push .output (fun _ => false) (.goto (fun _ => .transfer 0))))
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer .done Native.getIO Native.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem store_reader (a d : Bits) : Native.store a [] [] d .reader=a := rfl
theorem store_output (a d : Bits) : Native.store a [] [] d .output=d := rfl

theorem store_update_reader (a d bs : Bits) :
    Function.update (Native.store a [] [] d) .reader bs=Native.store bs [] [] d := by
  funext k
  cases k <;> rfl
theorem store_update_output (a d bs : Bits) :
    Function.update (Native.store a [] [] d) .output bs=Native.store a [] [] bs := by
  funext k
  cases k <;> rfl

/-- Three literal pops, each with its actual stack sweep charge. -/
theorem header_call (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .header,v,Native.store (header++payload) [] [] []⟩
      ⟨some (.prefix (.read .tagReady (.read .unary))),v,Native.store payload [] [] []⟩
      (6*payload.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,header,store_reader,store_update_reader]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      header,store_reader,store_update_reader]
    omega

theorem prefix_call (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.prefix (.read .tagReady (.read .unary))),v,
        Native.store (RegisteredScanGateRecord.bits g++tail) [] [] []⟩
      ⟨some .emit,last,Native.store tail [] [] (RegisteredScanGateRecord.bits g).reverse⟩
      (2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,⟨ticks,hr,hc⟩,ht⟩ := RegisteredScanGateRecordCost.prefix_complete_poly g tail [] v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.prefix .emit id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Native.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,List.append_nil,List.length_nil,Nat.add_zero] at hN hNC hc
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩,ht⟩

theorem emit_call (tail out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .emit,v,Native.store tail [] [] out⟩
      ⟨some (.transfer 0),v,Native.store tail [] [] (header.reverse++out)⟩
      (6*out.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,header,store_output,store_update_output]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_output,store_update_output]
    omega

theorem transferFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame S (transferCode k)=S k := by fin_cases k <;> rfl
theorem transferFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame (Function.update S k bs)=Function.update (transferFrame S) (transferCode k) bs := by
  funext j
  fin_cases k <;> cases j <;> rfl
theorem transferFrame_pair (a d : Bits) :
    transferFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=Native.store a [] [] d := by
  funext k
  cases k <;> rfl

theorem transfer_call (tail out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,Native.store tail [] [] out⟩
      ⟨some .done,Native.putIO v none,Native.store [] [] [] (tail.reverse++out)⟩
      (tail.length*(2*(tail.length+out.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution transferCode Label.transfer .done Native.getIO Native.putIO
    transferFrame transferFrame_at transferFrame_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (tail.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail out (Native.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Native.putIO_getIO,transferFrame_pair] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]

theorem done_call (out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,Native.store [] [] [] out⟩
      ⟨none,v,Native.store [] [] [] out⟩ 1 := by
  exact ⟨1,rfl,Nat.le_refl _⟩

def packetBudget (g : FiniteGateCode) (tail : Bits) : ℕ :=
  6*(RegisteredScanGateRecord.bits g++tail).length+16+
  2000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2+
  (6*(RegisteredScanGateRecord.bits g).length+16)+
  (tail.length*(2*(tail.length+(header.reverse++(RegisteredScanGateRecord.bits g).reverse).length)+5)+3)+1

theorem packet_complete_exact (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .header,v,Native.store (header++RegisteredScanGateRecord.bits g++tail) [] [] []⟩
      ⟨none,last,Native.store [] [] [] (RegisteredScanGateRecord.bits g++header++tail).reverse⟩
      (packetBudget g tail) ∧ last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,hp,ht⟩ := prefix_call g tail v
  have h0 := header_call (RegisteredScanGateRecord.bits g++tail) v
  have h1 := emit_call tail (RegisteredScanGateRecord.bits g).reverse last
  have h2 := transfer_call tail (header.reverse++(RegisteredScanGateRecord.bits g).reverse) last
  have h3 := done_call (tail.reverse++(header.reverse++(RegisteredScanGateRecord.bits g).reverse))
    (Native.putIO last none)
  refine ⟨Native.putIO last none,?_,ht⟩
  simpa only [packetBudget,List.append_assoc,List.append_nil,List.reverse_append,List.length_reverse]
    using (((h0.trans hp).trans h1).trans h2).trans h3

theorem packetBudget_le (g : FiniteGateCode) (tail : Bits) :
    packetBudget g tail ≤ 10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2 := by
  let r := (RegisteredScanGateRecord.bits g).length
  let t := tail.length
  let D := 1+r+t
  have hr : r ≤ D := by omega
  have ht : t ≤ D := by omega
  have hD : 1 ≤ D := by omega
  have hs : D ≤ D^2 := by nlinarith
  have hprod : t*(t+r) ≤ D*D := Nat.mul_le_mul ht (by omega)
  change packetBudget g tail ≤ 10000*D^2
  unfold packetBudget
  simp only [List.length_append,List.length_reverse,header,List.length_cons,List.length_nil]
  change 6*(r+t)+16+2000*D^2+(6*r+16)+(t*(2*(t+(3+r))+5)+3)+1 ≤ 10000*D^2
  nlinarith

/-- Actual tape cleanup leaves just the output bank; all prefix-reader work
banks and the unread-tail bank are emptied. -/
theorem packet_complete (g : FiniteGateCode) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .header,v,Native.store (header++RegisteredScanGateRecord.bits g++tail) [] [] []⟩
      ⟨none,last,Native.store [] [] [] (RegisteredScanGateRecord.bits g++header++tail).reverse⟩
      (10000*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) ∧
      last.tag.1.val=RegisteredScanGateRecord.tag g := by
  obtain ⟨last,he,ht⟩ := packet_complete_exact g tail v
  exact ⟨last,he.mono (packetBudget_le g tail),ht⟩

theorem init_eq (payload : Bits) :
    (TM2.init (.reader : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some .header,default,Native.store payload [] [] []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) .reader payload=
      Native.store payload [] [] [] := by funext k; cases k <;> rfl
  exact congrArg (fun S => (⟨some .header,default,S⟩ : TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (out : Bits) : Native.store [] [] [] out=
    Function.update (fun _ : Slot => []) .output out := by
  funext k
  cases k <;> rfl

/-- A single fixed finite raw TM0, with the caller's input reversal explicit.
No reversal of an ordinary forward packet is supplied for free. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ (g : FiniteGateCode) (tail : Bits),
        Runs M (header++RegisteredScanGateRecord.bits g++tail).reverse
          (RegisteredScanGateRecord.bits g++header++tail)
          (C*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2)
          (C*(1+(RegisteredScanGateRecord.bits g).length+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (.reader : Slot) (.output : Slot)
  refine ⟨q,M,20000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro g tail
  obtain ⟨last,⟨ticks,hr,hc⟩,_⟩ := packet_complete g tail default
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (.reader : Slot) (header++RegisteredScanGateRecord.bits g++tail).reverse.reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.output : Slot)
        (RegisteredScanGateRecord.bits g++header++tail).reverse⟩ := by
    rw [List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM (header++RegisteredScanGateRecord.bits g++tail).reverse
    (RegisteredScanGateRecord.bits g++header++tail) ticks last hrun
  let D := 1+(RegisteredScanGateRecord.bits g).length+tail.length
  have hD : 1 ≤ D := by omega
  have hlen : 1+(header++RegisteredScanGateRecord.bits g++tail).reverse.length ≤ 4*D := by
    simp only [List.length_reverse,List.length_append,header,List.length_cons,List.length_nil]
    dsimp only [D]
    omega
  have holen : 1+(RegisteredScanGateRecord.bits g++header++tail).length ≤ 4*D := by
    simp only [List.length_append,header,List.length_cons,List.length_nil]
    dsimp only [D]
    omega
  have hi := Nat.pow_le_pow_left hlen 2
  have ho := Nat.pow_le_pow_left holen 2
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (.reader : Slot) (header++RegisteredScanGateRecord.bits g++tail).reverse.reverse) ≤ 10000*D^2 := by
    rw [List.reverse_reverse,init_eq]
    exact hc
  have hb : C*((1+(header++RegisteredScanGateRecord.bits g++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (.reader : Slot) (header++RegisteredScanGateRecord.bits g++tail).reverse.reverse)+
      (1+(RegisteredScanGateRecord.bits g++header++tail).length)^2) ≤ (20000*C)*D^2 := by
    have hs : (1+(header++RegisteredScanGateRecord.bits g++tail).reverse.length)^2+
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
          (TM2.init (.reader : Slot) (header++RegisteredScanGateRecord.bits g++tail).reverse.reverse)+
        (1+(RegisteredScanGateRecord.bits g++header++tail).length)^2 ≤ 20000*D^2 := by
      nlinarith
    calc
      _ ≤ C*(20000*D^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGatePacketMachine

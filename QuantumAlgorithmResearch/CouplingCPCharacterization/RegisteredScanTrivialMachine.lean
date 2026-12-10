import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A single finite transducer for the three silent task removals and the
finish transition. Its branch is read from the tape. Replies are forward
records: 0 followed by the next envelope, or 11 followed by a finish event
and finished envelope. The 10 reply mode remains available for actions.
Only canonical inputs are specified; this is not a complete controller. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTrivialMachine
set_option autoImplicit false
open Turing

inductive Kind where
  | emptyWord | emptyErase | zeroRepeat | finish
  deriving DecidableEq,Fintype

def prefixBits : Kind → Bits
  | .emptyWord => [false,true,false]++natBits 5
  | .emptyErase => [false,true,true,false,false]
  | .zeroRepeat => [false,true,true,true,false]
  | .finish => [false,false]

def replyHeader : Kind → Bits
  | .finish => [true,true]++natBits 6++[true,true]
  | _ => [false,false]

def replyBits (kind : Kind) (tail : Bits) : Bits := replyHeader kind++tail

abbrev Slot := Fin 2
abbrev Local := Option Bool
inductive Label where | start | move (l : Fin 1) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start⟩

def store (reader output : Bits) : Slot → Bits | 0 => reader | _ => output
def getIO (v : Local) : Option Bool := v
def putIO (_ : Local) (v : Option Bool) : Local := v

def pushBits : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [],q => q
  | b::bs,q => .push 1 (fun _ => b) (pushBits bs q)

def expect (bit : Bool) (q : TM2.Stmt (fun _ : Slot => Bool) Label Local) :
    TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  .pop 0 (fun _ b => b) (.branch (fun v => v==some bit) q .halt)

def expectBits : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [],q => q
  | b::bs,q => expect b (expectBits bs q)

def readBranch (zero one : TM2.Stmt (fun _ : Slot => Bool) Label Local) :
    TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  .pop 0 (fun _ b => b) (.branch (fun v => v.getD false) one zero)

def seed (kind : Kind) : TM2.Stmt (fun _ : Slot => Bool) Label Local :=
  pushBits (replyHeader kind) (.goto (fun _ => .move 0))

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => expect false (readBranch (seed .finish)
      (readBranch (expectBits (natBits 5) (seed .emptyWord))
        (readBranch (expect false (seed .emptyErase)) (expect false (seed .zeroRepeat)))))
  | .move l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.move .done getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .done => .halt

theorem tag5_bits : natBits 5=[true,true,true,false,true,false,true] := rfl
theorem tag6_bits : natBits 6=[true,true,true,false,false,true,true] := rfl

theorem store_zero (reader output : Bits) : store reader output 0=reader := rfl
theorem store_one (reader output : Bits) : store reader output 1=output := rfl
theorem store_update_zero (reader output bs : Bits) :
    Function.update (store reader output) 0 bs=store bs output := by
  funext k; fin_cases k <;> rfl
theorem store_update_one (reader output bs : Bits) :
    Function.update (store reader output) 1 bs=store reader bs := by
  funext k; fin_cases k <;> rfl
theorem store_pair (a d : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d=store a d := by
  funext k; fin_cases k <;> rfl

/-- The finite decision tree really consumes the canonical prefix and
emits the chosen reply header. No kind is stored in its initial local. -/
theorem header_call (kind : Kind) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .start,v,store (prefixBits kind++tail) []⟩
      ⟨some (.move 0),last,store tail (replyHeader kind).reverse⟩
      (100*tail.length+1000) := by
  refine ⟨some (match kind with | .emptyWord => true | _ => false),1,?_,?_⟩
  all_goals cases kind
  all_goals
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,expect,expectBits,
      readBranch,seed,pushBits,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,prefixBits,replyHeader,
      tag5_bits,tag6_bits,store_zero,store_one,store_update_zero,store_update_one]
  all_goals omega

theorem move_call (a d : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.move 0),v,store a d⟩
      ⟨some .done,none,store [] (a.reverse++d)⟩
      (a.length*(2*(a.length+d.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.move .done getIO putIO
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (a.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run a d v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,putIO,store_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,← store_pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (output : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,none,store [] output⟩
      ⟨none,none,store [] output⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem header_length_le (kind : Kind) : (replyHeader kind).length ≤ 11 := by
  cases kind <;> simp [replyHeader,tag6_bits]
theorem prefix_length_le (kind : Kind) : (prefixBits kind).length ≤ 10 := by
  cases kind <;> simp [prefixBits,tag5_bits]

/-- The full suffix is transported by real stack operations. Only output
remains, containing the reverse of the forward driver reply. -/
theorem complete_poly (kind : Kind) (tail : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .start,v,store (prefixBits kind++tail) []⟩
      ⟨none,none,store [] (replyBits kind tail).reverse⟩
      (10000*(1+tail.length)^2) := by
  obtain ⟨last,hH⟩ := header_call kind tail v
  have hM := move_call tail (replyHeader kind).reverse last
  have h := (hH.trans hM).trans (done_call (tail.reverse++(replyHeader kind).reverse))
  have hlen := header_length_le kind
  have hD : 1 ≤ 1+tail.length := by omega
  have hDsq : 1+tail.length ≤ (1+tail.length)^2 := Nat.le_pow (by decide)
  have ht : tail.length ≤ 1+tail.length := by omega
  have hmul := Nat.mul_le_mul_left tail.length (show
      2*(tail.length+(replyHeader kind).reverse.length)+5 ≤ 27*(1+tail.length) by
    simp only [List.length_reverse]; omega)
  have hmul' := Nat.mul_le_mul ht (Nat.le_refl (27*(1+tail.length)))
  have hb : 100*tail.length+1000+
      (tail.length*(2*(tail.length+(replyHeader kind).reverse.length)+5)+3)+1 ≤
      10000*(1+tail.length)^2 := by nlinarith
  simpa only [replyBits,List.reverse_append] using h.mono hb

theorem init_eq (payload : Bits) :
    (TM2.init (0 : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some .start,none,store payload []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) 0 payload=store payload [] := by
    funext k; fin_cases k <;> rfl
  exact congrArg (fun S => (⟨some .start,none,S⟩ : TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

theorem output_eq (out : Bits) : store [] out=Function.update (fun _ : Slot => []) 1 out := by
  funext k; fin_cases k <;> rfl

/-- One machine and one constant precede all four kinds and all suffixes.
The output is a forward, mode-framed reply, not a reversed request. -/
theorem raw_machine :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ (kind : Kind) (tail : Bits),
        Runs M (prefixBits kind++tail).reverse (replyBits kind tail)
          (C*(1+tail.length)^2) (C*(1+tail.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program (0 : Slot) (1 : Slot)
  refine ⟨q,M,20000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro kind tail
  obtain ⟨ticks,hr,hc⟩ := complete_poly kind tail none
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
      (TM2.init (0 : Slot) (prefixBits kind++tail).reverse.reverse)=
      some ⟨none,none,Function.update (fun _ => []) (1 : Slot) (replyBits kind tail).reverse⟩ := by
    rw [List.reverse_reverse,init_eq,← output_eq]
    exact hr
  have hraw := hM (prefixBits kind++tail).reverse (replyBits kind tail) ticks none hrun
  have hi : 1+(prefixBits kind++tail).reverse.length ≤ 11*(1+tail.length) := by
    simp only [List.length_reverse,List.length_append]
    have hp := prefix_length_le kind
    omega
  have ho : 1+(replyBits kind tail).length ≤ 12*(1+tail.length) := by
    simp only [replyBits,List.length_append]
    have hp := header_length_le kind
    omega
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
      (TM2.init (0 : Slot) (prefixBits kind++tail).reverse.reverse) ≤ 10000*(1+tail.length)^2 := by
    rw [List.reverse_reverse,init_eq]
    exact hc
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+(prefixBits kind++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (0 : Slot) (prefixBits kind++tail).reverse.reverse)+
      (1+(replyBits kind tail).length)^2 ≤ 20000*(1+tail.length)^2 := by nlinarith
  have hb : C*((1+(prefixBits kind++tail).reverse.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        (TM2.init (0 : Slot) (prefixBits kind++tail).reverse.reverse)+
      (1+(replyBits kind tail).length)^2) ≤ (20000*C)*(1+tail.length)^2 := by
    calc
      _ ≤ C*(20000*(1+tail.length)^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

namespace Silent

inductive Label where | transfer (l : Fin 1) | drop | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.transfer 0⟩

/-- Restore the forward reply on the output bank, then consume its silent
mode cell. The next envelope is retained in forward stack order. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.transfer .drop getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .drop => .pop 1 (fun _ _ => none) (.goto (fun _ => .done))
  | .done => .halt

theorem transfer_call (input : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,store input []⟩
      ⟨some .drop,none,store [] input.reverse⟩
      (input.length*(2*input.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.transfer .drop getIO putIO
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl) v (input.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run input [] v)
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    id_eq,putIO,store_pair,List.append_nil] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,← store_pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

theorem drop_call (envelope : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .drop,none,store [] (false::envelope)⟩
      ⟨some .done,none,store [] envelope⟩ (2*envelope.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,store_one,store_update_one]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_one,store_update_one]
    omega

theorem done_call (out : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,none,store [] out⟩
      ⟨none,none,store [] out⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

theorem complete_poly (envelope : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0),v,store (false::envelope).reverse []⟩
      ⟨none,none,store [] envelope⟩ (100*(1+envelope.length)^2) := by
  have hT := transfer_call (false::envelope).reverse v
  simp only [List.reverse_reverse,List.length_reverse,List.length_cons] at hT
  have h := (hT.trans (drop_call envelope)).trans (done_call envelope)
  have hD : 1 ≤ 1+envelope.length := by omega
  have hDsq : 1+envelope.length ≤ (1+envelope.length)^2 := Nat.le_pow (by decide)
  have hb : (envelope.length+1)*(2*(envelope.length+1)+5)+3+
      (2*envelope.length+4)+1 ≤ 100*(1+envelope.length)^2 := by nlinarith
  exact h.mono hb

theorem init_eq (payload : Bits) :
    (TM2.init (0 : Slot) payload : TM2.Cfg (fun _ : Slot => Bool) Label Local)=
      ⟨some (.transfer 0),none,store payload []⟩ := by
  have he : Function.update (fun _ : Slot => ([] : Bits)) 0 payload=store payload [] := by
    funext k; fin_cases k <;> rfl
  exact congrArg (fun S => (⟨some (.transfer 0),none,S⟩ :
    TM2.Cfg (fun _ : Slot => Bool) Label Local)) he

end Silent

/-- A separate paid silent-mode resume machine. It consumes the actual
leading mode cell and reverses the retained envelope for the next request.
No action or finish reply is covered by this canonical silent contract. -/
theorem raw_silent_resume :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ envelope : Bits, Runs M (false::envelope) envelope.reverse
        (C*(1+envelope.length)^2) (C*(1+envelope.length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler Silent.program (0 : Slot) (1 : Slot)
  refine ⟨q,M,200*C,Nat.mul_pos (by decide) hC,?_⟩
  intro envelope
  obtain ⟨ticks,hr,hc⟩ := Silent.complete_poly envelope none
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Silent.program ticks
      (TM2.init (0 : Slot) (false::envelope).reverse)=
      some ⟨none,none,Function.update (fun _ => []) (1 : Slot) envelope.reverse.reverse⟩ := by
    rw [Silent.init_eq,List.reverse_reverse,← output_eq]
    exact hr
  have hraw := hM (false::envelope) envelope.reverse ticks none hrun
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Silent.program ticks
      (TM2.init (0 : Slot) (false::envelope).reverse) ≤ 100*(1+envelope.length)^2 := by
    rw [Silent.init_eq]
    exact hc
  have hD : 1 ≤ 1+envelope.length := by omega
  have hDsq : 1+envelope.length ≤ (1+envelope.length)^2 := Nat.le_pow (by decide)
  have hs : (1+(false::envelope).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Silent.program ticks (TM2.init (0 : Slot) (false::envelope).reverse)+
      (1+envelope.reverse.length)^2 ≤ 200*(1+envelope.length)^2 := by
    simp only [List.length_cons,List.length_reverse]
    nlinarith
  have hb : C*((1+(false::envelope).length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Silent.program ticks (TM2.init (0 : Slot) (false::envelope).reverse)+
      (1+envelope.reverse.length)^2) ≤ (200*C)*(1+envelope.length)^2 := by
    calc
      _ ≤ C*(200*(1+envelope.length)^2) := Nat.mul_le_mul_left C hs
      _ = _ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTrivialMachine

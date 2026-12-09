import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherPrefix
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! The positive singleton-repeat branch of the actual dispatcher program.
The old paid field scanner is called with the original restored request.
A real transfer then emits silent mode 0 and the expanded forward envelope.
No theorem for an arbitrary unreachable repeat task tail is asserted. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherRepeat
set_option autoImplicit false
open Turing
namespace C
export RegisteredScanDispatcherCore (Slot Local Label program readerOnly replyOnly bankOnly
  getIO putIO putIO_get repeatCode repeatFrame repeatFrame_at repeatFrame_update
  repeatFrame_initial repeatFrame_output getRepeat putRepeat putRepeat_get)
end C
namespace Old
export RegisteredScanConfiguredInitialRepeat (program store complete_poly)
end Old

/-- Embedding the whole original scanner includes its separate counter bank.
The caller local is arbitrary; no route or input parameter is supplied in it. -/
theorem repeat_call (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) (v : C.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program
      ⟨some (.repeat .start),v,C.readerOnly ([false,true,true,true]++natBits (j+1)++[false]++
        RegisteredScanConfiguredGate.configBits W ws V)⟩
      ⟨some .seedSilent,last,C.bankOnly .output (RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
        RegisteredScanConfiguredGate.configBits W ws V)⟩
      (1000000000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length)^3) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := Old.complete_poly N W ws V j (C.getRepeat v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution C.repeatCode RegisteredScanDispatcherCore.Label.repeat .seedSilent C.getRepeat C.putRepeat
    C.repeatFrame C.repeatFrame_at C.repeatFrame_update (fun _ _ => rfl) (fun _ _ _ => rfl)
    Old.program C.program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    C.putRepeat_get,C.repeatFrame_initial,C.repeatFrame_output] at hN hNC
  exact ⟨C.putRepeat v last,⟨ticks,hN,hNC.trans_le hc⟩⟩

/-- Only the source output bank and final reply bank are active here. -/
def adaptStore (output reply : Bits) : C.Slot → Bits
  | .bank .output => output
  | .reply => reply
  | _ => []

theorem adaptStore_output (output reply : Bits) : adaptStore output reply (.bank .output)=output := rfl
theorem adaptStore_reply (output reply : Bits) : adaptStore output reply .reply=reply := rfl
theorem adaptStore_update_reply (output reply bits : Bits) :
    Function.update (adaptStore output reply) .reply bits=adaptStore output bits := by
  funext k
  cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem adaptStore_initial (output : Bits) : adaptStore output []=C.bankOnly .output output := by
  funext k
  cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem adaptStore_final (reply : Bits) : adaptStore [] reply=C.replyOnly reply := by
  funext k
  cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem seed_call (output : Bits) (v : C.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program ⟨some .seedSilent,v,adaptStore output []⟩
      ⟨some (.move .silentReply 0),v,adaptStore output [false]⟩ 4 := by
  refine ⟨1,?_,?_⟩ <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,RegisteredScanDispatcherCore.program,
      RegisteredScanDispatcherCore.pushReply,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      adaptStore_reply,adaptStore_update_reply]

def adaptFrame (S : Fin 2 → Bits) : C.Slot → Bits := adaptStore (S 0) (S 1)
theorem adaptFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    adaptFrame S (RegisteredScanDispatcherCore.moveCode .silentReply k)=S k := by
  fin_cases k <;> rfl
theorem adaptFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bits : Bits) :
    adaptFrame (Function.update S k bits)=
      Function.update (adaptFrame S) (RegisteredScanDispatcherCore.moveCode .silentReply k) bits := by
  funext i
  fin_cases k <;> cases i with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem adaptFrame_pair (a b : Bits) : adaptFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=adaptStore a b := by
  funext k
  cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

/-- This is the actual mode adapter in the same dispatcher word: it reverses
all of the expanded envelope into the reply, keeping the real mode cell. -/
theorem move_call (output reply : Bits) (v : C.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program ⟨some (.move .silentReply 0),v,adaptStore output reply⟩
      ⟨some .done,C.putIO v none,adaptStore [] (output.reverse++reply)⟩
      (output.length*(2*(output.length+reply.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution (RegisteredScanDispatcherCore.moveCode .silentReply)
    (RegisteredScanDispatcherCore.Label.move .silentReply) .done C.getIO C.putIO adaptFrame adaptFrame_at adaptFrame_update
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram C.program (fun _ => rfl)
    v (output.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run output reply (C.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    C.putIO_get,adaptFrame_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem done_call (reply : Bits) (v : C.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program ⟨some .done,v,C.replyOnly reply⟩
      ⟨none,v,C.replyOnly reply⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

/-- A complete positive singleton-repeat branch, from the callee entry after
paid prefix restoration to the same program's final reply. Only the reply
bank remains; its reverse is mode 0 plus the complete expanded envelope. -/
theorem complete_poly (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) (v : C.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program
      ⟨some (.repeat .start),v,C.readerOnly ([false,true,true,true]++natBits (j+1)++[false]++
        RegisteredScanConfiguredGate.configBits W ws V)⟩
      ⟨none,last,C.replyOnly (false::(RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
        RegisteredScanConfiguredGate.configBits W ws V)).reverse⟩
      (1000010000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length)^3) := by
  let envelope := RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
    RegisteredScanConfiguredGate.configBits W ws V
  let D := 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length
  obtain ⟨last,hR⟩ := repeat_call N W ws V j v
  have hS := seed_call envelope last
  rw [adaptStore_initial] at hS
  have hM := move_call envelope [false] last
  rw [adaptStore_final] at hM
  have hD := done_call (envelope.reverse++[false]) (C.putIO last none)
  have he := ((hR.trans hS).trans hM).trans hD
  have hpos : 1 ≤ D := by dsimp [D]; omega
  have hD1 : D ≤ D^3 := Nat.le_pow (by decide)
  have hD2 : D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hpos]
  have hsize : envelope.length ≤ 15*D := by
    have h := RegisteredScanConfiguredInitialRepeatBits.request_expanded_length_le W ws V j
    simpa only [RegisteredScanConfiguredInitialRepeatBits.request_expanded,List.length_reverse] using h
  have hsize2 := Nat.pow_le_pow_left hsize 2
  have hfee : 1000000000*D^3+4+
      (envelope.length*(2*(envelope.length+[false].length)+5)+3)+1 ≤ 1000010000*D^3 := by
    simp only [List.length_cons,List.length_nil]
    nlinarith
  refine ⟨C.putIO last none,?_⟩
  simpa only [D,envelope,List.reverse_cons] using he.mono hfee



/-- A positive canonical natural field has a nonempty unary length prefix.
This proves a byte factorization; the counter remains runtime tape data. -/
theorem natBits_positive_head (j : ℕ) : ∃ tail : Bits, natBits (j+1)=true::tail := by
  have hlen : 0 < (j+1).bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_pos.mpr (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  refine ⟨List.replicate k true++[false]++(j+1).bits,?_⟩
  simp only [natBits,hk,List.replicate_succ,List.cons_append]

/-- The complete positive singleton transaction starts at the actual tape
probe. Its inspected first counter cell is restored with the whole prefix
before the same program executes the scanner and paid silent-mode transfer.
The branch counter is never supplied as an initial finite-control value. -/
theorem transaction_poly (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) (v : C.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution C.program
      ⟨some .probe,v,C.readerOnly ([false,true,true,true]++natBits (j+1)++[false]++
        RegisteredScanConfiguredGate.configBits W ws V)⟩
      ⟨none,last,C.replyOnly (false::(RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
        RegisteredScanConfiguredGate.configBits W ws V)).reverse⟩
      (1000020000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length)^3) := by
  obtain ⟨tail,htail⟩ := natBits_positive_head j
  let cfg := RegisteredScanConfiguredGate.configBits W ws V
  let unread := tail++[false]++cfg
  let D := 1+cfg.length+(natBits (j+1)).length
  have hinput : RegisteredScanDispatcherCore.probePrefix .positiveRepeat++unread=
      [false,true,true,true]++natBits (j+1)++[false]++cfg := by
    simp only [RegisteredScanDispatcherCore.probePrefix,unread,htail,List.append_assoc,
      List.cons_append,List.nil_append]
  have hlen : 1+unread.length=D := by
    have hf := congrArg List.length htail
    simp only [List.length_cons] at hf
    dsimp only [unread,D]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨first,hP⟩ := RegisteredScanDispatcherPrefix.complete .positiveRepeat unread v
  rw [hinput] at hP
  obtain ⟨last,hR⟩ := complete_poly N W ws V j first
  have hpos : 1 ≤ D := by dsimp [D]; omega
  have hD2 : D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hpos]
  have hprefix : 10000*(1+unread.length)^2 ≤ 10000*D^3 := by
    rw [hlen]
    exact Nat.mul_le_mul_left 10000 hD2
  have he := (hP.mono hprefix).trans hR
  have hfee : 10000*D^3+1000010000*D^3 ≤ 1000020000*D^3 := by omega
  refine ⟨last,?_⟩
  exact he.mono hfee

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherRepeat

import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid finite lookahead and restoration before the actual branch call.
The kind indexes canonical input bytes; the program obtains its route from
the cells it reads, not from an initial local or a mathematical oracle. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherPrefix
set_option autoImplicit false
open Turing
open RegisteredScanDispatcherCore

def probeStore (reader saved : Bits) : Slot → Bits
  | .bank .reader => reader | .savedPrefix => saved | _ => []

theorem readerOnly_probeStore (reader : Bits) : readerOnly reader=probeStore reader [] := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem probeStore_reader (r s : Bits) : probeStore r s (.bank .reader)=r := rfl
theorem probeStore_saved (r s : Bits) : probeStore r s .savedPrefix=s := rfl
theorem probeStore_update_reader (r s bs : Bits) :
    Function.update (probeStore r s) (.bank .reader) bs=probeStore bs s := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem probeStore_update_saved (r s bs : Bits) :
    Function.update (probeStore r s) .savedPrefix bs=probeStore r bs := by
  funext k; cases k with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

def lastBit : ProbeKind → Bool
  | .gate tag => decide (tag.val≠0)
  | .emptyWord | .measure | .positiveRepeat => true
  | _ => false

theorem probe_call (kind : ProbeKind) (tail : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (probePrefix kind++tail)⟩
      ⟨some (.restore (routeOf kind) 0),putIO v (some (lastBit kind)),
        probeStore tail (probePrefix kind).reverse⟩
      (200*tail.length+2000) := by
  have n0 : natBits 0=[false] := rfl
  have n1 : natBits 1=[true,false,true] := rfl
  have n2 : natBits 2=[true,true,false,false,true] := rfl
  have n3 : natBits 3=[true,true,false,true,true] := rfl
  have n4 : natBits 4=[true,true,true,false,false,false,true] := rfl
  have n5 : natBits 5=[true,true,true,false,true,false,true] := rfl
  rw [readerOnly_probeStore]
  cases kind <;> (first | (rename_i tag; fin_cases tag) | skip) <;>
    refine ⟨1,?_,?_⟩
  all_goals
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,probeStmt,wordProbe,
      readSaveExpect,readSaveBranch,leaf,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      probePrefix,routeOf,lastBit,getIO,putIO,n0,n1,n2,n3,n4,n5,
      probeStore_reader,probeStore_saved,probeStore_update_reader,probeStore_update_saved]
  all_goals omega

def restoreFrame (S : Fin 2 → Bits) : Slot → Bits := probeStore (S 1) (S 0)
theorem restoreFrame_at (S : Fin 2 → Bits) (k : Fin 2) :
    restoreFrame S (restoreCode k)=S k := by fin_cases k <;> rfl
theorem restoreFrame_update (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    restoreFrame (Function.update S k bs)=Function.update (restoreFrame S) (restoreCode k) bs := by
  funext j; fin_cases k <;> cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl
theorem restoreFrame_pair (a d : Bits) :
    restoreFrame (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=probeStore d a := by
  funext j; cases j with
  | bank i => cases i <;> rfl
  | counter => rfl | savedPrefix => rfl | reply => rfl | temporary => rfl

theorem restore_call (route : Route) (pref tail : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.restore route 0),v,probeStore tail pref.reverse⟩
      ⟨some (calleeEntry route),putIO v none,readerOnly (pref++tail)⟩
      (pref.length*(2*(pref.length+tail.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution restoreCode (Label.restore route) (calleeEntry route)
    getIO putIO restoreFrame restoreFrame_at restoreFrame_update
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (pref.reverse.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run pref.reverse tail (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    putIO_get,restoreFrame_pair,List.reverse_reverse] at hN hNC
  refine ⟨pref.reverse.length+1,?_,?_⟩
  · simpa only [readerOnly_probeStore] using hN
  · rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
    simp

theorem probePrefix_length_le (kind : ProbeKind) : (probePrefix kind).length≤10 := by
  cases kind with
  | gate tag => fin_cases tag <;> decide
  | _ => decide

theorem complete (kind : ProbeKind) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .probe,v,readerOnly (probePrefix kind++tail)⟩
      ⟨some (calleeEntry (routeOf kind)),last,readerOnly (probePrefix kind++tail)⟩
      (10000*(1+tail.length)^2) := by
  have h := (probe_call kind tail v).trans
    (restore_call (routeOf kind) (probePrefix kind) tail (putIO v (some (lastBit kind))))
  have hp := probePrefix_length_le kind
  have hD : 1≤1+tail.length := by omega
  have hsq : 1+tail.length≤(1+tail.length)^2 := Nat.le_pow (by decide)
  have hm := Nat.mul_le_mul hp (show 2*((probePrefix kind).length+tail.length)+5≤
      25*(1+tail.length) by omega)
  have hb : 200*tail.length+2000+
      ((probePrefix kind).length*(2*((probePrefix kind).length+tail.length)+5)+3)≤
      10000*(1+tail.length)^2 := by nlinarith
  exact ⟨_,h.mono hb⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcherPrefix

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A charged, physically executed raw adder call inside the word-join
program. The frame records every untouched parent bank. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinAdderCall
open PaidWordJoin

theorem callCode_injective : Function.Injective callCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [callCode]

def childFinal (word : Bits) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot → Bits :=
  Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot word.reverse

noncomputable def callResult (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (word : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode saved (childFinal word)

theorem callResult_output (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (word : Bits) :
    callResult saved word (.bank .output) = word.reverse := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode saved (childFinal word) (callCode .output) = _
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode saved (childFinal word) callCode_injective .output]
  simp [childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]

theorem callResult_raw (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (word : Bits) :
    callResult saved word (.bank .header) = [] := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode saved (childFinal word) (callCode .raw) = _
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode saved (childFinal word) callCode_injective .raw]
  simp [childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]

theorem callResult_preserves (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (word : Bits) (j : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot)
    (h : ∀ k, callCode k ≠ j) : callResult saved word j = saved j := by
  exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside callCode saved (childFinal word) j (by simpa using h)

/-- The input and output are the actual child machine tapes. Its execution,
all scratch cleanup, and the simulation clock are paid; unrelated parent
stacks are retained by the frame. -/
theorem call_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (word out : Bits) (time space : ℕ)
    (hlocal : getCall v = default)
    (hinput : ∀ k, saved (callCode k) = (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) word).stk k)
    (h : Runs M word out time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),v,saved⟩
      ⟨some (.reset .leftPrepare),putCall v default,callResult saved out⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word out time space h
  have hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode saved (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) word).stk = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same callCode saved _ callCode_injective
    exact hinput
  have hr' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) ticks
      ⟨some default,getCall v,(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) word).stk⟩ =
      some ⟨none,default,childFinal out⟩ := by
    simpa [hlocal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init, childFinal] using hr
  have hc' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) ticks
      ⟨some default,getCall v,(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) word).stk⟩ ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time := by
    simpa [hlocal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init] using hc
  obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution callCode Label.call (.reset .leftPrepare)
    getCall putCall (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode saved)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode saved data callCode_injective k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update callCode saved data callCode_injective k bits)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (program M)
    (fun _ => rfl) v ticks _ _ hr'
  have hv : putCall v (getCall v) = v := by
    cases v with | mk x y => cases y with | mk x y => cases y with | mk x y => cases y with | mk x y => rfl
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hv, hi, callResult] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hv, hi] using hC.trans_le hc'

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinAdderCall

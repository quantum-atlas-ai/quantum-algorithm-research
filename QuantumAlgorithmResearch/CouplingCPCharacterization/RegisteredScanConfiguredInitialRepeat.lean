import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatPred
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredFields
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A runtime positive initial repetition counter, beside a single embedded
common field-preparation bank. The predecessor is canonical tape data and
survives the complete field scan in its own spectator bank. No counter value,
source word, measurement wire list or swap word is compiled into control. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeat
set_option autoImplicit false
open Turing
abbrev CommonSlot := RegisteredScanConfiguredNatCopy.Slot
abbrev Local := RegisteredScanConfiguredNatCopy.Local
namespace Core
export RegisteredScanConfiguredNatCopy (getIO putIO putIO_getIO)
end Core
namespace Old
export RegisteredScanConfiguredRepeatOne (Label program store cfgTransfer_call tasksTransfer_call done_call)
end Old

inductive Slot where
  | bank (k : CommonSlot)
  | counter
  deriving DecidableEq,Fintype
inductive Label where
  | start | pred (l : RegisteredScanConfiguredNatPred.Label)
  | save (l : Fin 1) | skip
  | fields (l : RegisteredScanConfiguredFields.Label)
  | head | appendCounter (l : Fin 1) | tail
  | finish (l : Old.Label) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start⟩

def frame (counter : Bits) (S : CommonSlot → Bits) : Slot → Bits
  | .bank k => S k
  | .counter => counter

def store (reader cfg tasks output counter : Bits) : Slot → Bits :=
  frame counter (Old.store reader [] cfg tasks [] output)

def popBits : ℕ → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | 0, next => next
  | n+1, next => .pop (.bank .reader) (fun v _ => v) (popBits n next)

def pushTasks : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [], next => next
  | b::bs, next => .push (.bank .tasks) (fun _ => b) (pushTasks bs next)

def saveCode : Fin 2 → Slot | 0 => .bank .output | _ => .counter
def appendCode : Fin 2 → Slot | 0 => .counter | _ => .bank .tasks

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start => popBits 4 (.goto (fun _ => .pred (.read .unary)))
  | .pred l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.bank Label.pred (.save 0) id (fun _ v => v)
      (RegisteredScanConfiguredNatPred.program l)
  | .save l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt saveCode Label.save .skip Core.getIO Core.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .skip => .pop (.bank .reader) (fun v _ => v)
      (.goto (fun _ => .fields (.readN (.read .unary))))
  | .fields l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.bank Label.fields .head id (fun _ v => v)
      (RegisteredScanConfiguredFields.program l)
  | .head => pushTasks [true,true,true] (.goto (fun _ => .appendCounter 0))
  | .appendCounter l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt appendCode Label.appendCounter .tail
      Core.getIO Core.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .tail => pushTasks [false] (.goto (fun _ => .finish (.cfgTransfer 0)))
  | .finish l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.bank Label.finish .done id (fun _ v => v) (Old.program l)
  | .done => .halt

theorem frame_at (counter : Bits) (S : CommonSlot → Bits) (k : CommonSlot) :
    frame counter S (.bank k)=S k := rfl

theorem frame_update (counter : Bits) (S : CommonSlot → Bits) (k : CommonSlot) (bs : Bits) :
    frame counter (Function.update S k bs)=Function.update (frame counter S) (.bank k) bs := by
  funext j
  cases j <;> simp [frame,Function.update]

theorem native_frame (reader cfg tasks counter : Bits) :
    frame counter (RegisteredScanConfiguredNatCopy.store reader [] cfg tasks [])=
      store reader cfg tasks [] counter := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem pred_frame (reader cfg tasks output counter : Bits) :
    frame counter (RegisteredScanConfiguredNatPred.store reader [] [] [] cfg tasks [] output)=
      store reader cfg tasks output counter := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem store_reader (r cfg tasks output counter : Bits) : store r cfg tasks output counter (.bank .reader)=r := rfl
theorem store_tasks (r cfg tasks output counter : Bits) : store r cfg tasks output counter (.bank .tasks)=tasks := rfl

theorem store_update_reader (r cfg tasks output counter bs : Bits) :
    Function.update (store r cfg tasks output counter) (.bank .reader) bs=store bs cfg tasks output counter := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem store_update_tasks (r cfg tasks output counter bs : Bits) :
    Function.update (store r cfg tasks output counter) (.bank .tasks) bs=store r cfg bs output counter := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem start_call (payload : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .start,v,store ([false,true,true,true]++payload) [] [] [] []⟩
      ⟨some (.pred (.read .unary)),v,store payload [] [] [] []⟩
      (8*payload.length+25) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,popBits,TM2.stepAux,store_reader,store_update_reader]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,popBits,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_reader,store_update_reader]
    omega

theorem pred_call (j : ℕ) (tail : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.pred (.read .unary)),v,store (natBits (j+1)++tail) [] [] [] []⟩
      ⟨some (.save 0),last,store tail [] [] (natBits j).reverse []⟩
      (100000*(1+(natBits (j+1)).length+tail.length)^2) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredNatPred.complete_poly j tail [] [] [] [] v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Slot.bank Label.pred (.save 0) id (fun _ v => v)
    (frame []) (frame_at []) (frame_update []) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredNatPred.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    pred_frame,List.length_nil,Nat.add_zero,List.append_nil] at hN hNC hc
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

def saveFrame (reader : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  store reader [] [] (S 0) (S 1)
theorem saveFrame_at (reader : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    saveFrame reader S (saveCode k)=S k := by fin_cases k <;> rfl
theorem saveFrame_update (reader : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    saveFrame reader (Function.update S k bs)=Function.update (saveFrame reader S) (saveCode k) bs := by
  funext j
  fin_cases k <;> cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem saveFrame_pair (reader a b : Bits) :
    saveFrame reader (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=store reader [] [] a b := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem save_call (bits reader : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.save 0),v,store reader [] [] bits []⟩
      ⟨some .skip,Core.putIO v none,store reader [] [] [] bits.reverse⟩
      (bits.length*(2*bits.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution saveCode Label.save .skip Core.getIO Core.putIO
    (saveFrame reader) (saveFrame_at reader) (saveFrame_update reader)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (bits.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (Core.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Core.putIO_getIO,saveFrame_pair,List.append_nil] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]; simp⟩

theorem skip_call (payload counter : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .skip,v,store (false::payload) [] [] [] counter⟩
      ⟨some (.fields (.readN (.read .unary))),v,store payload [] [] [] counter⟩
      (2*payload.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,TM2.stepAux,store_reader,store_update_reader]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_reader,store_update_reader]
    omega

theorem fields_call (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (counter : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.fields (.readN (.read .unary))),v,
        store (RegisteredScanConfiguredGate.configBits W ws V) [] [] [] counter⟩
      ⟨some .head,last,store [] (RegisteredScanConfiguredGate.configBits W ws V).reverse
        (RegisteredScanConfiguredFields.taskPrefix W ws V).reverse [] counter⟩
      (100000000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length)^3) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredFields.complete_poly N W ws V v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Slot.bank Label.fields .head id (fun _ v => v)
    (frame counter) (frame_at counter) (frame_update counter) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredFields.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    native_frame] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem head_call (cfg tasks counter : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .head,v,store [] cfg tasks [] counter⟩
      ⟨some (.appendCounter 0),v,store [] cfg ([true,true,true]++tasks) [] counter⟩
      (6*tasks.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushTasks,TM2.stepAux,store_tasks,store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushTasks,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_tasks,store_update_tasks]
    omega

def appendFrame (cfg : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  store [] cfg (S 1) [] (S 0)
theorem appendFrame_at (cfg : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    appendFrame cfg S (appendCode k)=S k := by fin_cases k <;> rfl
theorem appendFrame_update (cfg : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    appendFrame cfg (Function.update S k bs)=Function.update (appendFrame cfg S) (appendCode k) bs := by
  funext j
  fin_cases k <;> cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem appendFrame_pair (cfg a b : Bits) :
    appendFrame cfg (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a b)=store [] cfg b [] a := by
  funext j
  cases j with
  | bank k => cases k <;> rfl
  | counter => rfl

theorem append_call (counter cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.appendCounter 0),v,store [] cfg tasks [] counter⟩
      ⟨some .tail,Core.putIO v none,store [] cfg (counter.reverse++tasks) [] []⟩
      (counter.length*(2*(counter.length+tasks.length)+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution appendCode Label.appendCounter .tail Core.getIO Core.putIO
    (appendFrame cfg) (appendFrame_at cfg) (appendFrame_update cfg)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (counter.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run counter tasks (Core.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Core.putIO_getIO,appendFrame_pair] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]⟩

theorem tail_call (cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .tail,v,store [] cfg tasks [] []⟩
      ⟨some (.finish (.cfgTransfer 0)),v,store [] cfg (false::tasks) [] []⟩
      (2*tasks.length+4) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushTasks,TM2.stepAux,store_tasks,store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushTasks,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      store_tasks,store_update_tasks]
    omega

theorem finish_call (cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.finish (.cfgTransfer 0)),v,store [] cfg tasks [] []⟩
      ⟨some .done,last,store [] [] [] (tasks.reverse++cfg.reverse) []⟩
      (cfg.length*(2*cfg.length+5)+3+
        (tasks.length*(2*(tasks.length+cfg.reverse.length)+5)+3)+1) := by
  have h₀ := Old.cfgTransfer_call cfg tasks [] v
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at h₀
  have h₁ := Old.tasksTransfer_call tasks cfg.reverse (Core.putIO v none)
  have h₂ := Old.done_call (tasks.reverse++cfg.reverse) (Core.putIO (Core.putIO v none) none)
  obtain ⟨ticks,hr,hc⟩ := (h₀.trans h₁).trans h₂
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution Slot.bank Label.finish .done id (fun _ v => v)
    (frame []) (frame_at []) (frame_update []) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Old.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at hN hNC
  exact ⟨_,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem done_call (output : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,store [] [] [] output []⟩
      ⟨none,v,store [] [] [] output []⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

/-- Complete runtime initial-positive-repeat expansion. The canonical old
counter is actually read and decremented before the configuration scan, and
the canonical predecessor field is actually transferred into the next task.
The final store has only the forward body/configuration output bank. -/
theorem complete_poly (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .start,v,store ([false,true,true,true]++natBits (j+1)++[false]++
        RegisteredScanConfiguredGate.configBits W ws V) [] [] [] []⟩
      ⟨none,last,store [] [] [] (RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
        RegisteredScanConfiguredGate.configBits W ws V) []⟩
      (1000000000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length+
        (natBits (j+1)).length)^3) := by
  let C := RegisteredScanConfiguredGate.configBits W ws V
  let P := RegisteredScanConfiguredInitialRepeatBits.taskPrefix W ws V
  let F := natBits (j+1)
  let K := natBits j
  let H := [true,true,true]++P.reverse
  let T := K.reverse++H
  let S := false::T
  have h₀ := start_call (F++false::C) v
  obtain ⟨v₁,h₁⟩ := pred_call j (false::C) v
  have h₂ := save_call K.reverse (false::C) v₁
  simp only [List.reverse_reverse,List.length_reverse] at h₂
  have h₃ := skip_call C K (Core.putIO v₁ none)
  obtain ⟨v₂,h₄⟩ := fields_call N W ws V K (Core.putIO v₁ none)
  have h₅ := head_call C.reverse P.reverse K v₂
  have h₆ := append_call K C.reverse H v₂
  have h₇ := tail_call C.reverse T (Core.putIO v₂ none)
  obtain ⟨v₃,h₈⟩ := finish_call C.reverse S (Core.putIO v₂ none)
  simp only [List.length_reverse,List.reverse_reverse] at h₈
  have h₉ := done_call (S.reverse++C) v₃
  have he := ((((((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈).trans h₉
  let D := 1+C.length+F.length
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hD2 : D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hD]
  have hD1 : D ≤ D^3 := by nlinarith [Nat.mul_le_mul_left D hD]
  have hC : C.length ≤ D := by dsimp [D]; omega
  have hK : K.length ≤ F.length := RegisteredScanConfiguredInitialRepeatBits.counter_length_le j
  have hKD : K.length ≤ D := by dsimp [D]; omega
  have hP : P.length ≤ 12*D := by
    dsimp only [P]
    rw [RegisteredScanConfiguredInitialRepeatBits.prefix_length]
    dsimp only [D,C]
    rw [RegisteredScanConfiguredGate.configBits_length]
    omega
  have hH : H.length ≤ 20*D := by
    dsimp [H]
    simp only [List.length_reverse]
    omega
  have hT : T.length ≤ 21*D := by
    dsimp [T]
    rw [List.length_append,List.length_reverse]
    omega
  have hS : S.length ≤ 22*D := by dsimp [S]; omega
  have hPredArg : 1+F.length+(false::C).length ≤ 2*D := by
    dsimp [D]
    omega
  have hFieldsArg : 1+C.length ≤ D := by dsimp [D]; omega
  have hstart : (F++false::C).length = D := by
    dsimp [D]
    rw [List.length_append,List.length_cons]
    omega
  have hcost : 8*(F++false::C).length+25+
      100000*(1+F.length+(false::C).length)^2+
      (K.length*(2*K.length+5)+3)+(2*C.length+4)+
      100000000*(1+C.length)^3+(6*P.reverse.length+16)+
      (K.length*(2*(K.length+H.length)+5)+3)+(2*T.length+4)+
      (C.length*(2*C.length+5)+3+(S.length*(2*(S.length+C.length)+5)+3)+1)+1 ≤
      1000000000*D^3 := by
    have hp := Nat.pow_le_pow_left hPredArg 2
    have hf := Nat.pow_le_pow_left hFieldsArg 3
    have hk2 := Nat.mul_le_mul hKD hKD
    have hkH := Nat.mul_le_mul hKD hH
    have hc2 := Nat.mul_le_mul hC hC
    have hs2 := Nat.mul_le_mul hS hS
    have hsC := Nat.mul_le_mul hS hC
    rw [hstart,List.length_reverse]
    nlinarith
  have he' := he.mono hcost
  refine ⟨v₃,?_⟩
  simpa only [C,P,F,K,H,T,S,D,RegisteredScanConfiguredInitialRepeatBits.body,
    RegisteredScanConfiguredInitialRepeatBits.taskPrefix,RegisteredScanConfiguredFields.taskPrefix,
    List.length_reverse,List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.append_nil,List.append_assoc,List.singleton_append] using he'

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredInitialRepeat

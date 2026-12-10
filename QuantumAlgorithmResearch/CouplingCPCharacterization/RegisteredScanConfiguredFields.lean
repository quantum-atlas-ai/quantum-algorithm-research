import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredRepeatOne
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Tape-driven preparation of the complete configuration and task-field
prefix. This program has no repetition counter or caller-supplied output
certificate. It reads N, W, ws and V from the canonical input, preserves each
field in cfg, and copies the three task payloads into tasks. All work banks
are empty on return. A caller can embed these common banks beside a retained
runtime counter; the repetition suffix and final transfers are not emitted
by this component. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredFields
set_option autoImplicit false
open Turing
namespace Nat
export RegisteredScanConfiguredNatCopy
  (Slot Local store getRead putRead getIO putIO putRead_getRead putIO_getIO)
end Nat
abbrev Slot := Nat.Slot
abbrev Local := Nat.Local

inductive Label where
  | readN (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | drainN (l : Fin 1)
  | head | wordW (l : RegisteredScanConfiguredWordCopy.Label)
  | eraseHead | wires (l : RegisteredScanConfiguredNatListCopy.Label)
  | vHead | wordV (l : RegisteredScanConfiguredWordCopy.Label) | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.readN (.read .unary)⟩

def pushTasks : Bits → TM2.Stmt (fun _ : Slot => Bool) Label Local →
    TM2.Stmt (fun _ : Slot => Bool) Label Local
  | [], next => next
  | b::bs, next => .push .tasks (fun _ => b) (pushTasks bs next)

def drainCode (_ : Fin 1) : Slot := .value
def wordStart : RegisteredScanConfiguredWordCopy.Label := .copy .tagReady (.read (.read .unary))

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .readN l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt RegisteredScanConfiguredNatCopy.readCode Label.readN (.drainN 0)
      Nat.getRead Nat.putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drainN l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode Label.drainN .head Nat.getIO Nat.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .head => pushTasks [false,true,false] (.goto (fun _ => .wordW wordStart))
  | .wordW l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.wordW .eraseHead id (fun _ v => v)
      (RegisteredScanConfiguredWordCopy.program l)
  | .eraseHead => pushTasks [true,true,false] (.goto (fun _ => .wires .loop))
  | .wires l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.wires .vHead id (fun _ v => v)
      (RegisteredScanConfiguredNatListCopy.program l)
  | .vHead => pushTasks [true,false] (.goto (fun _ => .wordV wordStart))
  | .wordV l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.wordV .done id (fun _ v => v)
      (RegisteredScanConfiguredWordCopy.program l)
  | .done => .halt

namespace ListCopy
export RegisteredScanConfiguredNatListCopy
  (store_tasks store_update_tasks drainFrame drainFrame_at drainFrame_update drainFrame_single)
end ListCopy

/-- The task prefix ends after V, before its next cons marker and counter. -/
def taskPrefix {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : Bits :=
  [false,true,false] ++ RegisteredScanControlBits.word W ++ [true,true,false] ++
    RegisteredScanControlBits.natList (ws.map Fin.val) ++ [true,false] ++ RegisteredScanControlBits.word V

theorem readN_call (n : ℕ) (tail : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.readN (.read .unary)),v,Nat.store (natBits n++tail) [] [] [] []⟩
      ⟨some (.drainN 0),RegisteredScanConfiguredNatCopy.readLast n v,
        Nat.store tail n.bits (natBits n).reverse [] []⟩
      (500*(1+(natBits n++tail).length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (Nat.getRead v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution RegisteredScanConfiguredNatCopy.readCode
    Label.readN (.drainN 0) Nat.getRead Nat.putRead
    (RegisteredScanConfiguredNatCopy.readFrame [] [])
    (RegisteredScanConfiguredNatCopy.readFrame_at [] [])
    (RegisteredScanConfiguredNatCopy.readFrame_update [] [])
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program program
    (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,Nat.putRead_getRead,RegisteredScanConfiguredNatCopy.readFrame_store,
    List.append_nil,List.length_nil,Nat.add_zero] at hN hNC hc
  exact ⟨ticks,hN,hNC.trans_le hc⟩

theorem drainN_call (value reader cfg : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drainN 0),v,Nat.store reader value cfg [] []⟩
      ⟨some .head,Nat.putIO v none,Nat.store reader [] cfg [] []⟩
      (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode Label.drainN .head Nat.getIO Nat.putIO
    (ListCopy.drainFrame reader cfg [] []) (ListCopy.drainFrame_at reader cfg [] [])
    (ListCopy.drainFrame_update reader cfg [] []) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) v (value.length+1) _ _
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (Nat.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,Nat.putIO_getIO,ListCopy.drainFrame_single] at hN hNC
  exact ⟨_,hN,by rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]⟩

theorem head_call (reader cfg : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .head,v,Nat.store reader [] cfg [] []⟩
      ⟨some (.wordW wordStart),v,Nat.store reader [] cfg [false,true,false] []⟩ 16 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushTasks,TM2.stepAux,
      ListCopy.store_tasks,ListCopy.store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushTasks,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      ListCopy.store_tasks,ListCopy.store_update_tasks]

theorem eraseHead_call (reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .eraseHead,v,Nat.store reader [] cfg tasks []⟩
      ⟨some (.wires .loop),v,Nat.store reader [] cfg ([false,true,true]++tasks) []⟩
      (6*tasks.length+16) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushTasks,TM2.stepAux,
      ListCopy.store_tasks,ListCopy.store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushTasks,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      ListCopy.store_tasks,ListCopy.store_update_tasks]
    omega

theorem vHead_call (reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .vHead,v,Nat.store reader [] cfg tasks []⟩
      ⟨some (.wordV wordStart),v,Nat.store reader [] cfg ([false,true]++tasks) []⟩
      (4*tasks.length+9) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,pushTasks,TM2.stepAux,
      ListCopy.store_tasks,ListCopy.store_update_tasks]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,pushTasks,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      ListCopy.store_tasks,ListCopy.store_update_tasks]
    omega

theorem wordW_call (W : List FiniteGateCode) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.wordW wordStart),v,Nat.store (RegisteredScanControlBits.word W++tail) [] cfg tasks []⟩
      ⟨some .eraseHead,last,Nat.store tail [] ((RegisteredScanControlBits.word W).reverse++cfg)
        ((RegisteredScanControlBits.word W).reverse++tasks) []⟩
      (20000*(1+(RegisteredScanControlBits.word W++tail).length+cfg.length+tasks.length)^3) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredWordCopy.complete_poly W tail cfg tasks v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.wordW .eraseHead id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredWordCopy.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,id_eq] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem wires_call (values : List ℕ) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.wires .loop),v,Nat.store (RegisteredScanControlBits.natList values++tail) [] cfg tasks []⟩
      ⟨some .vHead,last,Nat.store tail [] ((RegisteredScanControlBits.natList values).reverse++cfg)
        ((RegisteredScanControlBits.natList values).reverse++tasks) []⟩
      (4400*(1+(RegisteredScanControlBits.natList values++tail).length+cfg.length+tasks.length)^3) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredNatListCopy.complete_poly values tail cfg tasks [] v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.wires .vHead id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredNatListCopy.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,id_eq] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem wordV_call (V : List FiniteGateCode) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.wordV wordStart),v,Nat.store (RegisteredScanControlBits.word V++tail) [] cfg tasks []⟩
      ⟨some .done,last,Nat.store tail [] ((RegisteredScanControlBits.word V).reverse++cfg)
        ((RegisteredScanControlBits.word V).reverse++tasks) []⟩
      (20000*(1+(RegisteredScanControlBits.word V++tail).length+cfg.length+tasks.length)^3) := by
  obtain ⟨last,⟨ticks,hr,hc⟩⟩ := RegisteredScanConfiguredWordCopy.complete_poly V tail cfg tasks v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.wordV .done id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    RegisteredScanConfiguredWordCopy.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,id_eq] at hN hNC
  exact ⟨last,⟨ticks,hN,hNC.trans_le hc⟩⟩

theorem done_call (cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,v,Nat.store [] [] cfg tasks []⟩
      ⟨none,v,Nat.store [] [] cfg tasks []⟩ 1 := ⟨1,rfl,Nat.le_refl _⟩

/-- Complete actual field preparation, with two reverse accumulators and
all remaining banks empty. N appears only in the configuration copy. -/
theorem complete_poly (N : ℕ) (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.readN (.read .unary)),v,Nat.store
        (RegisteredScanConfiguredGate.configBits W ws V) [] [] [] []⟩
      ⟨none,last,Nat.store [] []
        (RegisteredScanConfiguredGate.configBits W ws V).reverse (taskPrefix W ws V).reverse []⟩
      (100000000*(1+(RegisteredScanConfiguredGate.configBits W ws V).length)^3) := by
  let nb := natBits N
  let wb := RegisteredScanControlBits.word W
  let ub := RegisteredScanControlBits.natList (ws.map Fin.val)
  let vb := RegisteredScanControlBits.word V
  let C := nb++(wb++(ub++vb))
  let cfg₁ := wb.reverse++nb.reverse
  let tasks₁ := wb.reverse++[false,true,false]
  let cfg₂ := ub.reverse++cfg₁
  let tasks₂ := ub.reverse++([false,true,true]++tasks₁)
  let cfg₃ := vb.reverse++cfg₂
  let tasks₃ := vb.reverse++([false,true]++tasks₂)
  let v₀ := Nat.putIO (RegisteredScanConfiguredNatCopy.readLast N v) none
  have h₁ := readN_call N (wb++(ub++vb)) v
  have h₂ := drainN_call N.bits (wb++(ub++vb)) nb.reverse
    (RegisteredScanConfiguredNatCopy.readLast N v)
  have h₃ := head_call (wb++(ub++vb)) nb.reverse v₀
  obtain ⟨v₁,h₄⟩ := wordW_call W (ub++vb) nb.reverse [false,true,false] v₀
  have h₅ := eraseHead_call (ub++vb) cfg₁ tasks₁ v₁
  obtain ⟨v₂,h₆⟩ := wires_call (ws.map Fin.val) vb cfg₁ ([false,true,true]++tasks₁) v₁
  have h₇ := vHead_call vb cfg₂ tasks₂ v₂
  obtain ⟨v₃,h₈⟩ := wordV_call V [] cfg₂ ([false,true]++tasks₂) v₂
  simp only [List.append_nil] at h₈
  have h₉ := done_call cfg₃ tasks₃ v₃
  have he := (((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈).trans h₉
  let D := 1+C.length
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hD2 : D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hD]
  have hD1 : D ≤ D^3 := by nlinarith [Nat.mul_le_mul_left D hD]
  have hnb : nb.length ≤ D := by dsimp [D,C]; simp only [List.length_append]; omega
  have hbits : N.bits.length ≤ D := by
    have hb : N.bits.length ≤ nb.length := by
      dsimp [nb]
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
      omega
    omega
  have harg₁ : 1+(wb++(ub++vb)).length+nb.reverse.length+[false,true,false].length ≤ 12*D := by
    dsimp [D,C]
    simp only [List.length_append,List.length_reverse]
    omega
  have harg₂ : 1+(ub++vb).length+cfg₁.length+([false,true,true]++tasks₁).length ≤ 12*D := by
    dsimp [cfg₁,tasks₁,D,C]
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega
  have harg₃ : 1+vb.length+cfg₂.length+([false,true]++tasks₂).length ≤ 12*D := by
    dsimp [cfg₂,tasks₂,cfg₁,tasks₁,D,C]
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega
  have htasks : tasks₁.length ≤ 20*D ∧ tasks₂.length ≤ 20*D := by
    dsimp [tasks₂,tasks₁,D,C]
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega
  have hcost : 500*(1+(natBits N++(wb++(ub++vb))).length)^2+
      (N.bits.length^2+3*N.bits.length+3)+16+
      20000*(1+(wb++(ub++vb)).length+nb.reverse.length+[false,true,false].length)^3+
      (6*tasks₁.length+16)+
      4400*(1+(ub++vb).length+cfg₁.length+([false,true,true]++tasks₁).length)^3+
      (4*tasks₂.length+9)+
      20000*(1+vb.length+cfg₂.length+([false,true]++tasks₂).length)^3+1 ≤ 100000000*D^3 := by
    have hp₁ := Nat.pow_le_pow_left harg₁ 3
    have hp₂ := Nat.pow_le_pow_left harg₂ 3
    have hp₃ := Nat.pow_le_pow_left harg₃ 3
    have hbits2 := Nat.pow_le_pow_left hbits 2
    have hread : 1+(natBits N++(wb++(ub++vb))).length = D := rfl
    rw [hread]
    simp only [List.length_reverse] at hp₁ hp₂ hp₃ ⊢
    nlinarith
  refine ⟨v₃,?_⟩
  have he' := he.mono hcost
  simpa only [nb,wb,ub,vb,C,cfg₃,cfg₂,cfg₁,tasks₃,tasks₂,tasks₁,D,
    taskPrefix,RegisteredScanConfiguredGate.configBits,List.reverse_append,List.reverse_reverse,
    List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.append_nil,List.append_assoc] using he'

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredFields

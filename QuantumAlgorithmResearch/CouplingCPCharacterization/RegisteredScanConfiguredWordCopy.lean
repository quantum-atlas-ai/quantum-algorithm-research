import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredNatCopy
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanControlBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag

/-! Tape-driven duplication of a canonical five-gate word. Tag 5 terminates
only in tag position. Address fields are copied as natural data, including 5.
No quantum gate is executed by this scanner. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredWordCopy
set_option autoImplicit false
open Turing
namespace Dual
export RegisteredScanConfiguredNatCopy (Slot Local store program getIO putIO getTag putTag putIO_getIO)
end Dual
abbrev Slot := Dual.Slot
abbrev Local := Dual.Local

inductive Phase where
  | tagReady | dispatch | firstReady | firstDone | secondReady | loop
  deriving DecidableEq,Fintype
inductive Label where
  | copy (ret : Phase) (l : RegisteredScanConfiguredNatCopy.Label)
  | transfer (l : Fin 1) | tag (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Label)
  | drain (ret : Phase) (l : Fin 1) | step (phase : Phase)
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.copy .tagReady (.read (.read .unary))⟩

def transferCode : Fin 2 → Slot | 0 => .value | _ => .tag
def tagCode (_ : Fin 1) : Slot := .tag
def drainCode (_ : Fin 1) : Slot := .value
def phaseProgram : Phase → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .tagReady => .goto (fun _ => .transfer 0)
  | .dispatch => .branch (fun v => decide (v.tag.1.val < 5))
      (.goto (fun _ => .copy .firstReady (.read (.read .unary)))) .halt
  | .firstReady => .goto (fun _ => .drain .firstDone 0)
  | .firstDone => .branch (fun v => decide (v.tag.1.val=4))
      (.goto (fun _ => .copy .secondReady (.read (.read .unary))))
      (.goto (fun _ => .copy .tagReady (.read (.read .unary))))
  | .secondReady => .goto (fun _ => .drain .loop 0)
  | .loop => .goto (fun _ => .copy .tagReady (.read (.read .unary)))

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .copy ret l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id (Label.copy ret) (.step ret) id (fun _ v => v) (Dual.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.tag .start) Dual.getIO Dual.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .tag l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt tagCode Label.tag (.step .dispatch) Dual.getTag Dual.putTag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.program l)
  | .drain ret l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode (Label.drain ret) (.step ret) Dual.getIO Dual.putIO
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .step phase => phaseProgram phase

def transferFrame (reader cfg tasks : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  Dual.store reader (S 0) cfg tasks (S 1)
def tagFrame (reader cfg tasks : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  Dual.store reader [] cfg tasks (S 0)
def drainFrame (reader cfg tasks tag : Bits) (S : Fin 1 → Bits) : Slot → Bits :=
  Dual.store reader (S 0) cfg tasks tag

theorem transferFrame_at (reader cfg tasks : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame reader cfg tasks S (transferCode k)=S k := by fin_cases k <;> rfl
theorem transferFrame_update (reader cfg tasks : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame reader cfg tasks (Function.update S k bs)=
      Function.update (transferFrame reader cfg tasks S) (transferCode k) bs := by
  funext j
  fin_cases k <;> cases j <;> rfl
theorem transferFrame_pair (reader cfg tasks a d : Bits) :
    transferFrame reader cfg tasks (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=Dual.store reader a cfg tasks d := by
  funext k
  cases k <;> rfl
theorem tagFrame_at (reader cfg tasks : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    tagFrame reader cfg tasks S (tagCode k)=S k := by fin_cases k; rfl
theorem tagFrame_update (reader cfg tasks : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    tagFrame reader cfg tasks (Function.update S k bs)=
      Function.update (tagFrame reader cfg tasks S) (tagCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl
theorem tagFrame_single (reader cfg tasks a : Bits) :
    tagFrame reader cfg tasks (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack a)=Dual.store reader [] cfg tasks a := by
  funext k
  cases k <;> rfl
theorem drainFrame_at (reader cfg tasks tag : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader cfg tasks tag S (drainCode k)=S k := by fin_cases k; rfl
theorem drainFrame_update (reader cfg tasks tag : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    drainFrame reader cfg tasks tag (Function.update S k bs)=
      Function.update (drainFrame reader cfg tasks tag S) (drainCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl
theorem drainFrame_single (reader cfg tasks tag a : Bits) :
    drainFrame reader cfg tasks tag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack a)=Dual.store reader a cfg tasks tag := by
  funext k
  cases k <;> rfl

def copyLast (n : ℕ) (v : Local) : Local :=
  Dual.putIO (RegisteredScanConfiguredNatCopy.readLast n v) none

theorem copy_call (ret : Phase) (n : ℕ) (tail cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy ret (.read (.read .unary))),v,Dual.store (natBits n++tail) [] cfg tasks tag⟩
      ⟨some (.step ret),copyLast n v,Dual.store tail n.bits ((natBits n).reverse++cfg)
        ((natBits n).reverse++tasks) tag⟩
      (1000*(1+(natBits n).length+tail.length+cfg.length+tasks.length)^2) := by
  obtain ⟨ticks,hr,hc⟩ := RegisteredScanConfiguredNatCopy.complete_exact n tail cfg tasks tag v
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id (Label.copy ret) (.step ret) id (fun _ v => v)
    id (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    Dual.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,id_eq] at hN hNC
  exact ⟨ticks,hN,hNC.trans_le hc⟩

theorem transfer_call (n : ℕ) (reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0),v,Dual.store reader n.bits cfg tasks []⟩
      ⟨some (.tag .start),Dual.putIO v none,Dual.store reader [] cfg tasks n.bits.reverse⟩
      (n.bits.length*(2*n.bits.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution transferCode Label.transfer (.tag .start) Dual.getIO Dual.putIO
    (transferFrame reader cfg tasks) (transferFrame_at reader cfg tasks) (transferFrame_update reader cfg tasks)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (n.bits.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run n.bits [] (Dual.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    List.append_nil,Dual.putIO_getIO,transferFrame_pair] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

theorem tag_call (n : Fin 8) (reader cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.tag .start),v,Dual.store reader [] cfg tasks n.val.bits.reverse⟩
      ⟨some (.step .dispatch),Dual.putTag v (n,none),Dual.store reader [] cfg tasks []⟩
      (30*(1+n.val.bits.length)^2) := by
  obtain ⟨hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.complete n (Dual.getTag v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution tagCode Label.tag (.step .dispatch) Dual.getTag Dual.putTag
    (tagFrame reader cfg tasks) (tagFrame_at reader cfg tasks) (tagFrame_update reader cfg tasks)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.program program (fun _ => rfl)
    v (n.val.bits.length+2) _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    tagFrame_single] at hN hNC
  exact ⟨_,hN,hNC.trans_le hc⟩

theorem drain_call (ret : Phase) (value reader cfg tasks tag : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain ret 0),v,Dual.store reader value cfg tasks tag⟩
      ⟨some (.step ret),Dual.putIO v none,Dual.store reader [] cfg tasks tag⟩
      (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode (Label.drain ret) (.step ret) Dual.getIO Dual.putIO
    (drainFrame reader cfg tasks tag) (drainFrame_at reader cfg tasks tag) (drainFrame_update reader cfg tasks tag)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v (value.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (Dual.getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    Dual.putIO_getIO,drainFrame_single] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]

def phaseNext : Phase → Local → Option Label
  | .tagReady,_ => some (.transfer 0)
  | .dispatch,v => if v.tag.1.val < 5 then some (.copy .firstReady (.read (.read .unary))) else none
  | .firstReady,_ => some (.drain .firstDone 0)
  | .firstDone,v => if v.tag.1.val=4 then some (.copy .secondReady (.read (.read .unary)))
      else some (.copy .tagReady (.read (.read .unary)))
  | .secondReady,_ => some (.drain .loop 0)
  | .loop,_ => some (.copy .tagReady (.read (.read .unary)))

theorem step_call (phase : Phase) (v : Local) (S : Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.step phase),v,S⟩ ⟨phaseNext phase v,v,S⟩ 1 := by
  refine ⟨1,?_,?_⟩
  · cases phase with
    | dispatch =>
      by_cases h : v.tag.1.val < 5 <;>
        simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,phaseProgram,TM2.stepAux,phaseNext,h]
    | firstDone =>
      by_cases h : v.tag.1.val=4 <;>
        simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,program,phaseProgram,TM2.stepAux,phaseNext,h]
    | tagReady | firstReady | secondReady | loop => rfl
  · cases phase <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,phaseProgram,
      TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

/-- The doubled unread length accounts for both eventual output copies. -/
def capacity (reader cfg tasks : Bits) : ℕ :=
  1+2*reader.length+cfg.length+tasks.length

theorem capacity_copy (field tail cfg tasks : Bits) :
    capacity tail (field.reverse++cfg) (field.reverse++tasks)=capacity (field++tail) cfg tasks := by
  simp [capacity,List.length_append,List.length_reverse]
  omega

theorem field_le_capacity (n : ℕ) (tail cfg tasks : Bits) :
    1+(natBits n).length+tail.length+cfg.length+tasks.length ≤
      capacity (natBits n++tail) cfg tasks := by
  simp [capacity,List.length_append]
  omega

def tagLast (n : Fin 8) (v : Local) : Local :=
  Dual.putTag (Dual.putIO (copyLast n.val v) none) (n,none)

theorem tag_field (n : Fin 8) (tail cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store (natBits n.val++tail) [] cfg tasks []⟩
      ⟨some (.step .dispatch),tagLast n v,
        Dual.store tail [] ((natBits n.val).reverse++cfg) ((natBits n.val).reverse++tasks) []⟩
      (2000*(capacity (natBits n.val++tail) cfg tasks)^2) := by
  have h₁ := copy_call .tagReady n.val tail cfg tasks [] v
  have h₂ := step_call .tagReady (copyLast n.val v)
    (Dual.store tail n.val.bits ((natBits n.val).reverse++cfg) ((natBits n.val).reverse++tasks) [])
  have h₃ := transfer_call n.val tail ((natBits n.val).reverse++cfg)
    ((natBits n.val).reverse++tasks) (copyLast n.val v)
  have h₄ := tag_call n tail ((natBits n.val).reverse++cfg)
    ((natBits n.val).reverse++tasks) (Dual.putIO (copyLast n.val v) none)
  refine (((h₁.trans h₂).trans h₃).trans h₄).mono ?_
  have hF := field_le_capacity n.val tail cfg tasks
  have hF₂ := Nat.mul_le_mul hF hF
  have hn : n.val.bits.length ≤ 3 := by fin_cases n <;> decide
  have hD : 1 ≤ capacity (natBits n.val++tail) cfg tasks := by
    simp [capacity,List.length_append]
    omega
  nlinarith

def addressLast (n : ℕ) (v : Local) : Local := Dual.putIO (copyLast n v) none

theorem address_tag (n : ℕ) (v : Local) : (addressLast n v).tag=v.tag := rfl

theorem address_field (ret next : Phase) (hn : ret=.firstReady ∧ next=.firstDone ∨
    ret=.secondReady ∧ next=.loop) (n : ℕ) (tail cfg tasks : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy ret (.read (.read .unary))),v,Dual.store (natBits n++tail) [] cfg tasks []⟩
      ⟨some (.step next),addressLast n v,
        Dual.store tail [] ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) []⟩
      (1100*(capacity (natBits n++tail) cfg tasks)^2) := by
  have h₁ := copy_call ret n tail cfg tasks [] v
  have h₂ := step_call ret (copyLast n v)
    (Dual.store tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) [])
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.step ret),copyLast n v,
        Dual.store tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) []⟩
      ⟨some (.drain next 0),copyLast n v,
        Dual.store tail n.bits ((natBits n).reverse++cfg) ((natBits n).reverse++tasks) []⟩ 1 := by
    rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h₂
  have h₃ := drain_call next n.bits tail ((natBits n).reverse++cfg)
    ((natBits n).reverse++tasks) [] (copyLast n v)
  refine ((h₁.trans h₂').trans h₃).mono ?_
  have hF := field_le_capacity n tail cfg tasks
  have hF₂ := Nat.mul_le_mul hF hF
  have hn' : n.bits.length ≤ (natBits n).length := by simp [natBits]
  have hD : 1 ≤ capacity (natBits n++tail) cfg tasks := by
    simp [capacity,List.length_append]
    omega
  have hnD : n.bits.length ≤ capacity (natBits n++tail) cfg tasks := by omega
  have hnD₂ := Nat.mul_le_mul hnD hnD
  nlinarith

theorem dispatch_call (v : Local) (S : Slot → Bits) (h : v.tag.1.val < 5) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.step .dispatch),v,S⟩
      ⟨some (.copy .firstReady (.read (.read .unary))),v,S⟩ 1 := by
  simpa only [phaseNext,if_pos h] using step_call .dispatch v S

theorem unary_next_call (v : Local) (S : Slot → Bits) (h : v.tag.1.val ≠ 4) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.step .firstDone),v,S⟩
      ⟨some (.copy .tagReady (.read (.read .unary))),v,S⟩ 1 := by
  simpa only [phaseNext,if_neg h] using step_call .firstDone v S

theorem binary_next_call (v : Local) (S : Slot → Bits) (h : v.tag.1.val = 4) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.step .firstDone),v,S⟩
      ⟨some (.copy .secondReady (.read (.read .unary))),v,S⟩ 1 := by
  simpa only [phaseNext,if_pos h] using step_call .firstDone v S

theorem unary_record (t : Fin 4) (a : ℕ) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store ((natBits t.val++natBits a)++tail) [] cfg tasks []⟩
      ⟨some (.copy .tagReady (.read (.read .unary))),last,
        Dual.store tail [] ((natBits t.val++natBits a).reverse++cfg)
          ((natBits t.val++natBits a).reverse++tasks) []⟩
      (5000*(capacity ((natBits t.val++natBits a)++tail) cfg tasks)^2) := by
  let tag : Fin 8 := ⟨t.val,by omega⟩
  let cfg' := (natBits t.val).reverse++cfg
  let tasks' := (natBits t.val).reverse++tasks
  let v' := tagLast tag v
  let v'' := addressLast a v'
  have h₁ := tag_field tag (natBits a++tail) cfg tasks v
  have h₂ := dispatch_call v' (Dual.store (natBits a++tail) [] cfg' tasks' [])
    (by change t.val < 5; omega)
  have h₃ := address_field .firstReady .firstDone (Or.inl ⟨rfl,rfl⟩)
    a tail cfg' tasks' v'
  have h₄ := unary_next_call v''
    (Dual.store tail [] ((natBits a).reverse++cfg') ((natBits a).reverse++tasks') [])
    (by change t.val ≠ 4; omega)
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  dsimp [cfg',tasks'] at h
  rw [capacity_copy] at h
  refine ⟨v'',?_⟩
  have hD : 1 ≤ capacity (natBits t.val++(natBits a++tail)) cfg tasks := by
    dsimp [capacity]; omega
  have hc : 2000*(capacity (natBits t.val++(natBits a++tail)) cfg tasks)^2+1+
      1100*(capacity (natBits t.val++(natBits a++tail)) cfg tasks)^2+1 ≤
      5000*(capacity (natBits t.val++(natBits a++tail)) cfg tasks)^2 := by nlinarith
  simpa only [List.reverse_append,List.append_assoc] using h.mono hc

theorem binary_record (a b : ℕ) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store ((natBits 4++natBits a++natBits b)++tail) [] cfg tasks []⟩
      ⟨some (.copy .tagReady (.read (.read .unary))),last,
        Dual.store tail [] ((natBits 4++natBits a++natBits b).reverse++cfg)
          ((natBits 4++natBits a++natBits b).reverse++tasks) []⟩
      (5000*(capacity ((natBits 4++natBits a++natBits b)++tail) cfg tasks)^2) := by
  let cfg' := (natBits 4).reverse++cfg
  let tasks' := (natBits 4).reverse++tasks
  let cfg'' := (natBits a).reverse++cfg'
  let tasks'' := (natBits a).reverse++tasks'
  let v' := tagLast (4 : Fin 8) v
  let v'' := addressLast a v'
  let last := addressLast b v''
  have h₁ := tag_field (4 : Fin 8) (natBits a++(natBits b++tail)) cfg tasks v
  have h₂ := dispatch_call v' (Dual.store (natBits a++(natBits b++tail)) [] cfg' tasks' [])
    (by change (4 : ℕ) < 5; decide)
  have h₃ := address_field .firstReady .firstDone (Or.inl ⟨rfl,rfl⟩)
    a (natBits b++tail) cfg' tasks' v'
  have h₄ := binary_next_call v''
    (Dual.store (natBits b++tail) [] cfg'' tasks'' []) rfl
  have h₅ := address_field .secondReady .loop (Or.inr ⟨rfl,rfl⟩)
    b tail cfg'' tasks'' v''
  have h₆ := step_call .loop last
    (Dual.store tail [] ((natBits b).reverse++cfg'') ((natBits b).reverse++tasks'') [])
  have h := ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆
  dsimp [cfg'',tasks'',cfg',tasks'] at h
  simp only [capacity_copy] at h
  refine ⟨last,?_⟩
  let D := capacity (natBits 4++(natBits a++(natBits b++tail))) cfg tasks
  have hD : 1 ≤ D := by dsimp [D,capacity]; omega
  have hc : 2000*D^2+1+1100*D^2+1+1100*D^2+1 ≤ 5000*D^2 := by nlinarith
  simpa only [phaseNext,List.reverse_append,List.append_assoc] using h.mono hc

theorem record_call (g : FiniteGateCode) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store (RegisteredScanGateRecord.bits g++tail) [] cfg tasks []⟩
      ⟨some (.copy .tagReady (.read (.read .unary))),last,
        Dual.store tail [] ((RegisteredScanGateRecord.bits g).reverse++cfg)
          ((RegisteredScanGateRecord.bits g).reverse++tasks) []⟩
      (5000*(capacity (RegisteredScanGateRecord.bits g++tail) cfg tasks)^2) := by
  cases g with
  | h a | x a | t a | tdg a =>
    first
    | simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
        RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
        Option.toList_none,List.flatMap_nil,List.append_nil] using
          unary_record (0 : Fin 4) a tail cfg tasks v
    | simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
        RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
        Option.toList_none,List.flatMap_nil,List.append_nil] using
          unary_record (1 : Fin 4) a tail cfg tasks v
    | simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
        RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
        Option.toList_none,List.flatMap_nil,List.append_nil] using
          unary_record (2 : Fin 4) a tail cfg tasks v
    | simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
        RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
        Option.toList_none,List.flatMap_nil,List.append_nil] using
          unary_record (3 : Fin 4) a tail cfg tasks v
  | cx a b =>
    simpa only [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
      Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      binary_record a b tail cfg tasks v

theorem end_call (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,Dual.store (natBits 5++tail) [] cfg tasks []⟩
      ⟨none,last,Dual.store tail [] ((natBits 5).reverse++cfg) ((natBits 5).reverse++tasks) []⟩
      (3000*(capacity (natBits 5++tail) cfg tasks)^2) := by
  have h₁ := tag_field (5 : Fin 8) tail cfg tasks v
  have h₂ := step_call .dispatch (tagLast (5 : Fin 8) v)
    (Dual.store tail [] ((natBits 5).reverse++cfg) ((natBits 5).reverse++tasks) [])
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.step .dispatch),tagLast (5 : Fin 8) v,
        Dual.store tail [] ((natBits 5).reverse++cfg) ((natBits 5).reverse++tasks) []⟩
      ⟨none,tagLast (5 : Fin 8) v,
        Dual.store tail [] ((natBits 5).reverse++cfg) ((natBits 5).reverse++tasks) []⟩ 1 := h₂
  refine ⟨_,(h₁.trans h₂').mono ?_⟩
  change 2000*(capacity (natBits 5++tail) cfg tasks)^2+1 ≤
    3000*(capacity (natBits 5++tail) cfg tasks)^2
  have hD : 1 ≤ capacity (natBits 5++tail) cfg tasks := by dsimp [capacity]; omega
  nlinarith

def budget (W : List FiniteGateCode) (tail cfg tasks : Bits) : ℕ :=
  5000*(W.length+1)*(capacity (RegisteredScanControlBits.word W++tail) cfg tasks)^2

/-- Complete tape-driven word duplication, including its tag-position end marker. -/
theorem complete (W : List FiniteGateCode) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store (RegisteredScanControlBits.word W++tail) [] cfg tasks []⟩
      ⟨none,last,Dual.store tail [] ((RegisteredScanControlBits.word W).reverse++cfg)
        ((RegisteredScanControlBits.word W).reverse++tasks) []⟩
      (budget W tail cfg tasks) := by
  induction W generalizing cfg tasks v with
  | nil =>
    obtain ⟨last,h⟩ := end_call tail cfg tasks v
    refine ⟨last,h.mono ?_⟩
    simp only [budget,List.length_nil,RegisteredScanControlBits.word_nil]
    omega
  | cons g gs ih =>
    let cfg' := (RegisteredScanGateRecord.bits g).reverse++cfg
    let tasks' := (RegisteredScanGateRecord.bits g).reverse++tasks
    obtain ⟨middle,hr⟩ := record_call g (RegisteredScanControlBits.word gs++tail) cfg tasks v
    obtain ⟨last,hi⟩ := ih cfg' tasks' middle
    have he := hr.trans hi
    have hcap : capacity (RegisteredScanControlBits.word gs++tail) cfg' tasks' =
        capacity (RegisteredScanControlBits.word (g::gs)++tail) cfg tasks := by
      dsimp only [cfg',tasks']
      rw [capacity_copy,RegisteredScanControlBits.word_cons,List.append_assoc]
    refine ⟨last,?_⟩
    have hc : 5000*(capacity (RegisteredScanGateRecord.bits g++
        (RegisteredScanControlBits.word gs++tail)) cfg tasks)^2+
        budget gs tail cfg' tasks' ≤ budget (g::gs) tail cfg tasks := by
      simp only [budget,hcap,List.length_cons,RegisteredScanControlBits.word_cons,List.append_assoc]
      exact le_of_eq (by ring)
    simpa only [RegisteredScanControlBits.word_cons,List.append_assoc,List.reverse_append]
      using he.mono hc

theorem word_length_ge (W : List FiniteGateCode) :
    W.length+1 ≤ (RegisteredScanControlBits.word W).length := by
  induction W with
  | nil => decide
  | cons g gs ih =>
    have hg : 0 < (RegisteredScanGateRecord.bits g).length := by
      simp only [RegisteredScanGateRecord.bits,List.length_append,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
      omega
    rw [RegisteredScanControlBits.word_cons,List.length_append]
    simp only [List.length_cons]
    omega

theorem complete_poly (W : List FiniteGateCode) (tail cfg tasks : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.copy .tagReady (.read (.read .unary))),v,
        Dual.store (RegisteredScanControlBits.word W++tail) [] cfg tasks []⟩
      ⟨none,last,Dual.store tail [] ((RegisteredScanControlBits.word W).reverse++cfg)
        ((RegisteredScanControlBits.word W).reverse++tasks) []⟩
      (20000*(1+(RegisteredScanControlBits.word W++tail).length+cfg.length+tasks.length)^3) := by
  obtain ⟨last,h⟩ := complete W tail cfg tasks v
  refine ⟨last,h.mono ?_⟩
  let D := 1+(RegisteredScanControlBits.word W++tail).length+cfg.length+tasks.length
  have hcount : W.length+1 ≤ D := by
    have hW := word_length_ge W
    dsimp [D]
    rw [List.length_append]
    omega
  have hcap : capacity (RegisteredScanControlBits.word W++tail) cfg tasks ≤ 2*D := by
    dsimp [capacity,D]
    omega
  change 5000*(W.length+1)*(capacity (RegisteredScanControlBits.word W++tail) cfg tasks)^2 ≤ 20000*D^3
  calc
    _ ≤ 5000*D*(2*D)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hcount) (Nat.pow_le_pow_left hcap 2)
    _ = _ := by ring

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredWordCopy

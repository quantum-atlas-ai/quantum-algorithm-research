import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanGateRecord
import Qatlib.Concepts.QueryComplexity.DegreeMethod.BitWordNaturalExecution
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag

/-! Actual finite-stack parsing and re-emission of a native gate prefix.
Addresses remain binary tape data. The unread suffix and emitted prefix are
separate output banks; this is not a complete serialized controller transaction
or a raw TM0 event/state result. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecordMachine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
open Turing

inductive Slot where
  | reader | markers | payload | value | temporary | output | tag
  deriving DecidableEq
instance : Fintype Slot := Fintype.ofList [.reader, .markers, .payload, .value, .temporary, .output, .tag] (by intro x; cases x <;> simp)
structure Local where
  reader : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local
  tag : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Local
  io : Option Bool
  deriving Fintype
instance : Inhabited Local := ⟨⟨default,default,none⟩⟩
inductive Phase where
  | tagReady | dispatch | firstReady | firstDone | secondReady | finish
  deriving DecidableEq
instance : Fintype Phase := Fintype.ofList [.tagReady, .dispatch, .firstReady, .firstDone, .secondReady, .finish] (by intro x; cases x <;> simp)
inductive Label where
  | read (ret : Phase) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | transfer (l : Fin 1)
  | tag (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Label)
  | drain (ret : Phase) (l : Fin 1)
  | step (phase : Phase)
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.read .tagReady (.read .unary)⟩

def store (reader value tag output : Bits) : Slot → Bits
  | .reader => reader | .value => value | .tag => tag | .output => output | _ => []
def getRead (v : Local) := v.reader
def putRead (v : Local) (r : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := {v with reader:=r}
def getTag (v : Local) := v.tag
def putTag (v : Local) (t : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.Local) : Local := {v with tag:=t}
def getIO (v : Local) := v.io
def putIO (v : Local) (b : Option Bool) : Local := {v with io:=b}

theorem putRead_getRead (v : Local) : putRead v (getRead v)=v := by cases v; rfl
theorem putIO_getIO (v : Local) : putIO v (getIO v)=v := by cases v; rfl

def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .value | .temporary => .temporary | .output => .output
def transferCode : Fin 2 → Slot | 0 => .value | _ => .tag
def tagCode (_ : Fin 1) : Slot := .tag
def drainCode (_ : Fin 1) : Slot := .value

def phaseProgram : Phase → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .tagReady => .goto (fun _ => .transfer 0)
  | .dispatch => .branch (fun v => decide (v.tag.1.val < 5))
      (.goto (fun _ => .read .firstReady (.read .unary))) .halt
  | .firstReady => .goto (fun _ => .drain .firstDone 0)
  | .firstDone => .branch (fun v => decide (v.tag.1.val=4))
      (.goto (fun _ => .read .secondReady (.read .unary))) (.goto (fun _ => .step .finish))
  | .secondReady => .goto (fun _ => .drain .finish 0)
  | .finish => .halt

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .read ret l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode (Label.read ret) (.step ret) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.tag .start) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .tag l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt tagCode Label.tag (.step .dispatch) getTag putTag (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.program l)
  | .drain ret l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt drainCode (Label.drain ret) (.step ret) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .step phase => phaseProgram phase

def readFrame (tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits) : Slot → Bits
  | .reader => S .reader | .markers => S .markers | .payload => S .payload
  | .value => S .value | .temporary => S .temporary | .output => S .output | .tag => tag
def transferFrame (reader out : Bits) (S : Fin 2 → Bits) : Slot → Bits :=
  store reader (S 0) (S 1) out
def tagFrame (reader out : Bits) (S : Fin 1 → Bits) : Slot → Bits := store reader [] (S 0) out
def drainFrame (reader out : Bits) (S : Fin 1 → Bits) : Slot → Bits := store reader (S 0) [] out

theorem readFrame_store (reader value out : Bits) :
    readFrame [] (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store reader [] [] value [] out)=store reader value [] out := by
  funext k
  cases k <;> rfl
theorem transferFrame_pair (reader out a d : Bits) :
    transferFrame reader out (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair a d)=store reader a d out := by
  funext k
  cases k <;> rfl
theorem drainFrame_single (reader out a : Bits) :
    drainFrame reader out (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack a)=store reader a [] out := by
  funext k
  cases k <;> rfl

theorem readFrame_at (tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot) :
    readFrame tag S (readCode k)=S k := by cases k <;> rfl
theorem readFrame_update (tag : Bits) (S : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Bits) (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot) (bs : Bits) :
    readFrame tag (Function.update S k bs)=Function.update (readFrame tag S) (readCode k) bs := by
  funext j
  cases k <;> cases j <;> rfl
theorem transferFrame_at (reader out : Bits) (S : Fin 2 → Bits) (k : Fin 2) :
    transferFrame reader out S (transferCode k)=S k := by fin_cases k <;> rfl
theorem transferFrame_update (reader out : Bits) (S : Fin 2 → Bits) (k : Fin 2) (bs : Bits) :
    transferFrame reader out (Function.update S k bs)=
      Function.update (transferFrame reader out S) (transferCode k) bs := by
  funext j
  fin_cases k <;> cases j <;> rfl
theorem tagFrame_at (reader out : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    tagFrame reader out S (tagCode k)=S k := by fin_cases k; rfl
theorem tagFrame_update (reader out : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    tagFrame reader out (Function.update S k bs)=Function.update (tagFrame reader out S) (tagCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl
theorem drainFrame_at (reader out : Bits) (S : Fin 1 → Bits) (k : Fin 1) :
    drainFrame reader out S (drainCode k)=S k := by fin_cases k; rfl
theorem drainFrame_update (reader out : Bits) (S : Fin 1 → Bits) (k : Fin 1) (bs : Bits) :
    drainFrame reader out (Function.update S k bs)=
      Function.update (drainFrame reader out S) (drainCode k) bs := by
  funext j
  fin_cases k
  cases j <;> rfl

/-- A real canonical read/re-emit call. The address is retained as binary
data in `value`; the saved finite tag is unchanged. -/
theorem read_call (ret : Phase) (n : ℕ) (tail out : Bits) (v : Local) :
    ∃ ticks,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.read ret (.read .unary)),v,store (natBits n++tail) [] [] out⟩=
        some ⟨some (.step ret),putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),
          store tail n.bits [] ((natBits n).reverse++out)⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.read ret (.read .unary)),v,store (natBits n++tail) [] [] out⟩ ≤
          500*(1+(natBits n++tail).length+out.length)^2 := by
  obtain ⟨ticks,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail out (getRead v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution readCode (Label.read ret) (.step ret) getRead putRead
    (readFrame []) (readFrame_at []) (readFrame_update [])
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program program (fun _ => rfl) v ticks _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at hN hNC
  simp only [putRead_getRead,readFrame_store] at hN hNC
  exact ⟨ticks,hN,hNC.trans_le hc⟩

theorem transfer_call (n : ℕ) (reader out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.transfer 0),v,store reader n.bits [] out⟩
      ⟨some (.tag .start),putIO v none,store reader [] n.bits.reverse out⟩
      (n.bits.length*(2*n.bits.length+5)+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution transferCode Label.transfer (.tag .start) getIO putIO
    (transferFrame reader out) (transferFrame_at reader out) (transferFrame_update reader out)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram program (fun _ => rfl)
    v (n.bits.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run n.bits [] (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    List.append_nil] at hN hNC
  simp only [putIO_getIO,transferFrame_pair] at hN hNC
  refine ⟨n.bits.length+1,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock]
  simp

theorem tag_call (n : Fin 8) (reader out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.tag .start),v,store reader [] n.val.bits.reverse out⟩
      ⟨some (.step .dispatch),putTag v (n,none),store reader [] [] out⟩
      (30*(1+n.val.bits.length)^2) := by
  obtain ⟨hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.complete n (getTag v)
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution tagCode Label.tag (.step .dispatch) getTag putTag
    (tagFrame reader out) (tagFrame_at reader out) (tagFrame_update reader out)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TinyTag.program program (fun _ => rfl)
    v (n.val.bits.length+2) _ _ hr
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at hN hNC
  exact ⟨_,hN,hNC.trans_le hc⟩

theorem drain_call (ret : Phase) (value reader out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain ret 0),v,store reader value [] out⟩
      ⟨some (.step ret),putIO v none,store reader [] [] out⟩ (value.length^2+3*value.length+3) := by
  obtain ⟨hN,hNC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution drainCode (Label.drain ret) (.step ret) getIO putIO
    (drainFrame reader out) (drainFrame_at reader out) (drainFrame_update reader out)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl)
    v (value.length+1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run value (getIO v))
  simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at hN hNC
  simp only [putIO_getIO,drainFrame_single] at hN hNC
  refine ⟨_,hN,?_⟩
  rw [hNC,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock]

def readFee (n : ℕ) (tail out : Bits) : ℕ := 500*(1+(natBits n++tail).length+out.length)^2
def transferFee (n : ℕ) : ℕ := n.bits.length*(2*n.bits.length+5)+3
def tagFee (n : ℕ) : ℕ := 30*(1+n.bits.length)^2
def drainFee (n : ℕ) : ℕ := n.bits.length^2+3*n.bits.length+3
def tagBudget (n : ℕ) (tail out : Bits) : ℕ := readFee n tail out+1+transferFee n+tagFee n+1
def fieldBudget (n : ℕ) (tail out : Bits) : ℕ := readFee n tail out+1+drainFee n

private theorem control (phase : Phase) (next : Option Label) (v : Local) (S : Slot → Bits)
    (hs : TM2.stepAux (phaseProgram phase) v S=⟨next,v,S⟩)
    (hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (phaseProgram phase) v S=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.step phase),v,S⟩ ⟨next,v,S⟩ 1 := by
  refine ⟨1,?_,?_⟩
  · change some (TM2.stepAux (phaseProgram phase) v S)=some ⟨next,v,S⟩
    rw [hs]
  · change 1+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (phaseProgram phase) v S+0 ≤ 1
    rw [hc]

/-- Actual tag read, re-emission and finite-control classification precede
the first address. The saved output contains the original canonical tag. -/
theorem tag_complete (n : Fin 5) (tail out : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .tagReady (.read .unary)),v,store (natBits n.val++tail) [] [] out⟩
      ⟨some (.read .firstReady (.read .unary)),last,store tail [] [] ((natBits n.val).reverse++out)⟩
      (tagBudget n.val tail out) ∧ last.tag.1.val=n.val := by
  let n8 : Fin 8 := ⟨n.val,by have hn:=n.isLt;omega⟩
  let out1 := (natBits n.val).reverse++out
  let v1 := putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.val.bits none),none)
  let v2 := putIO v1 none
  let v3 := putTag v2 (n8,none)
  obtain ⟨ticks,hr,hc⟩ := read_call .tagReady n.val tail out v
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (readFee n.val tail out) := ⟨ticks,hr,hc⟩
  have e2 := control .tagReady (some (.transfer 0)) v1 (store tail n.val.bits [] out1) rfl rfl
  have e3 := transfer_call n.val tail out1 v1
  have e4 := tag_call n8 tail out1 v2
  have e5 := control .dispatch (some (.read .firstReady (.read .unary))) v3 (store tail [] [] out1)
    (by simp [phaseProgram,TM2.stepAux,v3,putTag,n8,n.isLt])
    (by simp [phaseProgram,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,v3,putTag,n8,n.isLt])
  exact ⟨v3,(((e1.trans e2).trans e3).trans e4).trans e5,rfl⟩

def fieldReady (second : Bool) : Phase := if second then .secondReady else .firstReady
def fieldDone (second : Bool) : Phase := if second then .finish else .firstDone
def fieldLocal (v : Local) (n : ℕ) : Local :=
  putIO (putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)) none

/-- One arbitrary-width address is really read and re-emitted, then its
binary value bank is consumed before the next field. -/
theorem field_complete (second : Bool) (n : ℕ) (tail out : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read (fieldReady second) (.read .unary)),v,store (natBits n++tail) [] [] out⟩
      ⟨some (.step (fieldDone second)),fieldLocal v n,store tail [] [] ((natBits n).reverse++out)⟩
      (fieldBudget n tail out) := by
  let out1 := (natBits n).reverse++out
  let v1 := putRead v ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
  obtain ⟨ticks,hr,hc⟩ := read_call (fieldReady second) n tail out v
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ (readFee n tail out) := ⟨ticks,hr,hc⟩
  have e2 := control (fieldReady second) (some (.drain (fieldDone second) 0)) v1
    (store tail n.bits [] out1)
    (by cases second <;> rfl) (by cases second <;> rfl)
  have e3 := drain_call (fieldDone second) n.bits tail out1 v1
  exact (e1.trans e2).trans e3

def unaryBudget (n a : ℕ) (tail out : Bits) : ℕ :=
  tagBudget n (natBits a++tail) out+fieldBudget a tail ((natBits n).reverse++out)+1+1

theorem unary_complete (n : Fin 4) (a : ℕ) (tail out : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .tagReady (.read .unary)),v,store (natBits n.val++natBits a++tail) [] [] out⟩
      ⟨none,last,store tail [] [] ((natBits n.val++natBits a).reverse++out)⟩
      (unaryBudget n.val a tail out) ∧ last.tag.1.val=n.val := by
  let n5 : Fin 5 := ⟨n.val,by have hn:=n.isLt;omega⟩
  obtain ⟨v1,e1,ht⟩ := tag_complete n5 (natBits a++tail) out v
  let out1 := (natBits n.val).reverse++out
  let out2 := (natBits a).reverse++out1
  let v2 := fieldLocal v1 a
  have e2 := field_complete false a tail out1 v1
  have ht2 : v2.tag.1.val≠4 := by
    change v1.tag.1.val≠4
    have ht' : v1.tag.1.val=n.val := by simpa only [n5] using ht
    rw [ht']
    exact Nat.ne_of_lt n.isLt
  have e3 := control .firstDone (some (.step .finish)) v2 (store tail [] [] out2)
    (by simp [phaseProgram,TM2.stepAux,ht2]) (by simp [phaseProgram,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,ht2])
  have e4 := control .finish none v2 (store tail [] [] out2) rfl rfl
  refine ⟨v2,?_,ht⟩
  simpa only [unaryBudget,List.append_assoc,List.reverse_append,fieldReady,fieldDone,
    Bool.false_eq_true,if_false,out1,out2] using ((e1.trans e2).trans e3).trans e4

def binaryBudget (a d : ℕ) (tail out : Bits) : ℕ :=
  tagBudget 4 (natBits a++natBits d++tail) out+
    fieldBudget a (natBits d++tail) ((natBits 4).reverse++out)+1+
    fieldBudget d tail ((natBits a).reverse++((natBits 4).reverse++out))+1

/-- Both distinct address fields are re-emitted in order; the first address
is not lost when the value bank is reused for the second one. -/
theorem binary_complete (a d : ℕ) (tail out : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .tagReady (.read .unary)),v,store (natBits 4++natBits a++natBits d++tail) [] [] out⟩
      ⟨none,last,store tail [] [] ((natBits 4++natBits a++natBits d).reverse++out)⟩
      (binaryBudget a d tail out) ∧ last.tag.1.val=4 := by
  obtain ⟨v1,e1,ht⟩ := tag_complete (4 : Fin 5) (natBits a++natBits d++tail) out v
  simp only [List.append_assoc] at e1
  let out1 := (natBits 4).reverse++out
  let out2 := (natBits a).reverse++out1
  let out3 := (natBits d).reverse++out2
  let v2 := fieldLocal v1 a
  let v3 := fieldLocal v2 d
  have e2 := field_complete false a (natBits d++tail) out1 v1
  have ht2 : v2.tag.1.val=4 := ht
  have e3 := control .firstDone (some (.read .secondReady (.read .unary))) v2
    (store (natBits d++tail) [] [] out2)
    (by simp [phaseProgram,TM2.stepAux,ht2]) (by simp [phaseProgram,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,ht2])
  have e4 := field_complete true d tail out2 v2
  have e5 := control .finish none v3 (store tail [] [] out3) rfl rfl
  refine ⟨v3,?_,ht⟩
  simpa only [binaryBudget,List.append_assoc,List.reverse_append,fieldReady,fieldDone,
    Bool.false_eq_true,if_false,if_true,out1,out2,out3,
    show (4 : Fin 5).val = 4 by rfl] using
      (((e1.trans e2).trans e3).trans e4).trans e5

def prefixBudget : FiniteGateCode → Bits → Bits → ℕ
  | .h a => unaryBudget 0 a | .x a => unaryBudget 1 a
  | .t a => unaryBudget 2 a | .tdg a => unaryBudget 3 a
  | .cx a d => binaryBudget a d

/-- A real finite TM2 native prefix transducer with a quantitative sweep
clock. This contract keeps suffix and event on separate banks; no free raw
TM0 residual-bank decoder or controller-state serialization is claimed. -/
theorem prefix_complete (g : FiniteGateCode) (tail out : Bits) (v : Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read .tagReady (.read .unary)),v,store (RegisteredScanGateRecord.bits g++tail) [] [] out⟩
      ⟨none,last,store tail [] [] ((RegisteredScanGateRecord.bits g).reverse++out)⟩
      (prefixBudget g tail out) ∧ last.tag.1.val=RegisteredScanGateRecord.tag g := by
  cases g with
  | h a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using
        unary_complete (0 : Fin 4) a tail out v
  | x a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using
        unary_complete (1 : Fin 4) a tail out v
  | t a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using
        unary_complete (2 : Fin 4) a tail out v
  | tdg a => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using
        unary_complete (3 : Fin 4) a tail out v
  | cx a d => simpa [RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
      RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,prefixBudget,List.append_assoc] using
        binary_complete a d tail out v

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanGateRecordMachine

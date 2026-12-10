import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellStep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Observed
open Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One actual threshold-stopping Pell search transition. Four original fields
are parsed and two real little-endian payloads select the runtime branch.
Both branches physically assemble their four-field result. Arithmetic and
original-field residues remain explicit until the paid residual compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchStep
abbrev Input := PellSearchData.State
inductive Slot where
 | raw | reader | markers | payload | value | temp | hold | cmpLeft | cmpRight | field (i : Fin 4)
 | addition (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot) | pell (k : PaidPellStep.Slot)
 | pair (advance : Bool) (k : PaidFractionMultiplicationAdditionHandoff.Slot) | prefix (advance : Bool) (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | prefixOut | join (k : PaidFractionMultiplicationAdditionHandoff.Slot) | output
 deriving DecidableEq,Fintype
inductive Label where
 | start (l : Fin 1) | read (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | drain (i : Fin 4) (l : Fin 1) | retain (i : Fin 4) (stage : Bool) (l : Fin 1) | reset (i : Fin 4)
 | compareInit | compare (l : Fin 1) | branch | increment | addition (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label)
 | pair (advance : Bool) (l : PaidFractionMultiplicationAdditionHandoff.Label) | pell (l : PaidPellStep.Label)
 | prefix (advance : Bool) (l : PaidFractionMultiplicationAdditionHandoff.Label) | join (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local × PaidPellStep.Local × Symbol
instance : Inhabited Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag := ⟨.eq⟩
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getCmp (v : Local) := v.2.1
def putCmp (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Local) : Local := (v.1,w,v.2.2)
def getAdd (v : Local) := v.2.2.1
def putAdd (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getPell (v : Local) := v.2.2.2.1
def putPell (v : Local) (w : PaidPellStep.Local) : Local := (v.1,v.2.1,v.2.2.1,w,v.2.2.2.2)
def getIO (v : Local) := v.2.2.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,v.2.2.1,v.2.2.2.1,w)
def startCode : Fin 2 → Slot | 0 => .raw | _ => .reader
def readCode (i : Fin 4) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
 | .reader => .reader | .markers => .markers | .payload => .payload | .value => .value
 | .temporary => .temp | .output => .field i
def retainCode (i : Fin 4) (stage : Bool) : Fin 2 → Slot
 | 0 => if stage then .hold else .value
 | _ => if stage then (if i=0 then .cmpRight else .cmpLeft) else .hold
def afterRead (i : Fin 4) : Label := if i=0 ∨ i=3 then .retain i false 0 else .drain i 0
def afterField (i : Fin 4) : Label :=
 if h:i.val+1<4 then .read ⟨i.val+1,h⟩ (.read .unary) else .compareInit
def compareCode : Fin 2 → Slot | 0 => .cmpLeft | _ => .cmpRight
def addCode (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot) : Slot := if k=.raw then .field 1 else .addition k
def pairCode (w : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .field 2 | .second => .field 3
 | .input => .pell (if w then PaidPellStep.rawSlot else PaidPellStep.outputSlot) | k => .pair w k
def prefixCode (w : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .field 0 | .second => if w then .addition .output else .field 1
 | .input => .prefixOut | k => .prefix w k
def joinCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .prefixOut | .second => .pell PaidPellStep.outputSlot | .input => .output | k => .join k
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (readCode i) (Label.read i) (afterRead i) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => .value) (Label.drain i) (.reset i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .retain i stage l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (retainCode i stage) (Label.retain i stage)
     (if stage then .reset i else .retain i true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .reset i => .load (fun _ => default) (.goto (fun _ => afterField i))
 | .compareInit => .load (fun v => putCmp v (.eq,none,none)) (.goto (fun _ => .compare 0))
 | .compare l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt compareCode Label.compare .branch getCmp putCmp (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.program l)
 | .branch => .branch (fun v => decide ((getCmp v).1=.lt))
     (.load (fun _ => default) (.goto (fun _ => .increment)))
     (.load (fun _ => default) (.goto (fun _ => .pair false default)))
 | .increment => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.field 1) (natBits 1) (.goto (fun _ => .addition default))
 | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt addCode Label.addition (.pair true default) getAdd putAdd (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
 | .pair w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (pairCode w) (Label.pair w) (if w then .pell default else .prefix false default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .pell l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.pell Label.pell (.prefix true default) getPell putPell (PaidPellStep.program l)
 | .prefix w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (prefixCode w) (Label.prefix w) (.join default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .join l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt joinCode Label.join .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _ => default) .halt
structure Store where
 reader : Bits
 value : Bits
 hold : Bits
 left : Bits
 right : Bits
 fields : Fin 4 → Bits
 addOut : Bits
 pell : PaidPellStep.Slot → Bits
 headWord : Bits
 output : Bits
def empty : Store := ⟨[],[],[],[],[],fun _=>[],[],fun _=>[],[],[]⟩
def tape (raw : Bits) (S : Store) : Slot → Bits
 | .raw => raw | .reader => S.reader | .value => S.value | .hold => S.hold
 | .cmpLeft => S.left | .cmpRight => S.right | .field i => S.fields i
 | .addition .output => S.addOut | .pell k => S.pell k | .prefixOut => S.headWord | .output => S.output | _ => []
def input (x : Input) := PellSearchData.encode x
def initial (x : Input) : Config := TM2.init rawSlot (input x).reverse
def residual (x : Input) : PaidPellStep.Slot → Bits :=
 if x.second<x.threshold then Function.update (PaidPellStep.finalState x.first x.second) PaidPellStep.outputSlot [] else fun _=>[]
def finalState (x : Input) : Slot → Bits :=
 tape [] {empty with pell := residual x,output := (PellSearchData.encode (PellSearchData.step x)).reverse}
def budget (x : Input) := 10000000*(1+(input x).length)^2
def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local := ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc




private theorem startCode_inj : Function.Injective startCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_inj (i : Fin 4) : Function.Injective (readCode i) := by
 intro a b h; cases a <;> cases b <;> simp_all [readCode]
private theorem retainCode_inj (i : Fin 4) (s : Bool) : Function.Injective (retainCode i s) := by
 intro a b h; fin_cases i <;> cases s <;> fin_cases a <;> fin_cases b <;> simp_all [retainCode]
private theorem compareCode_inj : Function.Injective compareCode := by
 intro a b h; fin_cases a <;> fin_cases b <;> simp_all [compareCode]
private theorem addCode_inj : Function.Injective addCode := by
 intro a b h; simp only [addCode] at h; split_ifs at h <;> simp_all
private theorem pairCode_inj (w : Bool) : Function.Injective (pairCode w) := by
 intro a b h; cases w <;> cases a <;> cases b <;> simp_all [pairCode]
private theorem prefixCode_inj (w : Bool) : Function.Injective (prefixCode w) := by
 intro a b h; cases w <;> cases a <;> cases b <;> simp_all [prefixCode]
private theorem joinCode_inj : Function.Injective joinCode := by
 intro a b h; cases a <;> cases b <;> simp_all [joinCode]

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
 ⟨some (.read 0 (.read .unary)),default,tape [] {empty with reader:=bits}⟩ (20*(1+bits.length)^2) := by
 have hi : (TM2.init rawSlot bits.reverse:Config)=⟨some (.start 0),default,tape bits.reverse empty⟩ := by
  unfold TM2.init; congr 1; funext k; cases k with
  | addition k => cases k <;> simp [tape,empty,rawSlot]
  | _ => simp [tape,empty,rawSlot]
 rw [hi]
 have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 refine lift startCode startCode_inj Label.start (.read 0 (.read .unary)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k; fin_cases k <;> rfl
 · intro k; fin_cases k <;> rfl
 · intro j hj; cases j with
   | raw => exact (hj 0 rfl).elim
   | reader => exact (hj 1 rfl).elim
   | addition k => cases k <;> rfl
   | _ => rfl

def retainStore (S : Store) (i : Fin 4) (bits : Bits) : Store :=
 if i=0 then {S with value:=[],hold:=[],right:=bits} else {S with value:=[],hold:=[],left:=bits}

theorem retain_call (i : Fin 4) (bits : Bits) (S : Store) (v : Local)
 (hv:S.value=bits) (hh:S.hold=[]) (hc:(if i=0 then S.right else S.left)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.retain i false 0),v,tape [] S⟩
 ⟨some (.reset i),putIO v none,tape [] (retainStore S i bits)⟩ (40*(1+bits.length)^2) := by
 let T := {S with value:=[],hold:=bits.reverse}
 have e0 := lift (retainCode i false) (retainCode_inj i false) (Label.retain i false) (.retain i true 0)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  v (tape [] S) (tape [] T) _ _ 0 none (20*(1+bits.length)^2)
  ⟨bits.length+1,by simpa only [List.append_nil] using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits [] (getIO v),
   (by have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits [] (getIO v); simp only [List.length_nil,Nat.add_zero] at h; rw [h]; nlinarith)⟩
  (by intro k; fin_cases k <;> simp [retainCode,tape,hv,hh])
  (by intro k; fin_cases k <;> rfl)
  (by intro j hj; cases j with
   | value => exact (hj 0 rfl).elim
   | hold => exact (hj 1 rfl).elim
   | addition k => cases k <;> rfl
   | _ => rfl)
 have e1 := lift (retainCode i true) (retainCode_inj i true) (Label.retain i true) (.reset i)
  getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  (putIO v none) (tape [] T) (tape [] (retainStore S i bits)) _ _ 0 none (20*(1+bits.length)^2)
  ⟨bits.reverse.length+1,by simpa only [List.reverse_reverse,List.append_nil,getIO,putIO] using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] none,
   (by have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] none; simp only [List.length_nil,Nat.add_zero,List.length_reverse] at h; simp only [List.length_reverse,getIO,putIO]; rw [h]; nlinarith)⟩
  (by intro k; fin_cases k <;> by_cases hi:i=0 <;> simp_all [retainCode,tape,T])
  (by intro k; fin_cases k <;> by_cases hi:i=0 <;> simp [retainCode,retainStore,tape,hi])
  (by
   intro j hj
   by_cases hi:i=0
   · simp only [retainStore,if_pos hi]
     cases j with
     | addition k => cases k <;> rfl
     | hold => exact (hj 0 rfl).elim
     | cmpRight => exact (hj 1 (by simp [retainCode,hi])).elim
     | _ => rfl
   · simp only [retainStore,if_neg hi]
     cases j with
     | addition k => cases k <;> rfl
     | hold => exact (hj 0 rfl).elim
     | cmpLeft => exact (hj 1 (by simp [retainCode,hi])).elim
     | _ => rfl)
 have he : 20*(1+bits.length)^2+20*(1+bits.length)^2=40*(1+bits.length)^2 := by ring
 simpa only [putIO,he] using e0.trans e1


def readStore (S : Store) (i : Fin 4) (n : ℕ) (tail : Bits) : Store :=
 {S with reader:=tail,value:=n.bits,fields:=Function.update S.fields i (natBits n).reverse}
def fieldResult (S : Store) (i : Fin 4) (n : ℕ) (tail : Bits) : Store :=
 if i=0 ∨ i=3 then retainStore (readStore S i n tail) i n.bits
 else {readStore S i n tail with value:=[]}

theorem field_call (i : Fin 4) (n : ℕ) (tail : Bits) (S : Store) (W : ℕ)
 (hr:S.reader=natBits n++tail) (hv:S.value=[]) (hf:S.fields i=[]) (hh:S.hold=[])
 (hcmp:(if i=0 then S.right else S.left)=[])
 (hl:(natBits n++tail).length≤W) (hn:n.bits.length≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.read i (.read .unary)),default,tape [] S⟩
 ⟨some (afterField i),default,tape [] (fieldResult S i n tail)⟩ (600*(1+W)^2) := by
 obtain ⟨ticks,hread,hcost⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead default)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hread hcost
 let v := putRead default (readLast n)
 have e0 := lift (readCode i) (readCode_inj i) (Label.read i) (afterRead i) getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default (tape [] S) (tape [] (readStore S i n tail)) _ _ _ _ _ ⟨ticks,hread,hcost⟩
  (by intro k; cases k <;> simp [readCode,tape,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store,hr,hv,hf])
  (by intro k; cases k <;> simp [readCode,tape,readStore,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store])
  (by
   intro j hj
   cases j with
   | reader => exact (hj .reader rfl).elim
   | value => exact (hj .value rfl).elim
   | field j =>
     have hji:j≠i:=fun h=>hj .output (by subst j; rfl)
     simp [tape,readStore,hji]
   | addition k => cases k <;> rfl
   | _ => rfl)
 have hl2:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have hn2:=Nat.pow_le_pow_left (Nat.add_le_add_left hn 1) 2
 have h1:1≤(1+W)^2:=Nat.one_le_pow 2 _ (by omega)
 by_cases hi:i=0 ∨ i=3
 · have e1:=retain_call i n.bits (readStore S i n tail) v rfl hh hcmp
   have e2:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.reset i),putIO v none,tape [] (retainStore (readStore S i n tail) i n.bits)⟩
    ⟨some (afterField i),default,tape [] (retainStore (readStore S i n tail) i n.bits)⟩ 1:=⟨1,rfl,le_rfl⟩
   have er:= (by simpa only [afterRead,if_pos hi] using e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _)
   have e:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := (er.trans e1).trans e2
   apply (by simpa only [fieldResult,if_pos hi] using e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _).mono
   nlinarith only [hl2,hn2,h1]
 · have hd:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run n.bits (getIO v)
   have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock n.bits (getIO v)
   have e1:=lift (fun _ : Fin 1=>.value) (fun _ _ _=>Subsingleton.elim _ _)
    (Label.drain i) (.reset i) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
    v (tape [] (readStore S i n tail)) (tape [] {readStore S i n tail with value:=[]})
    _ _ _ _ _ ⟨n.bits.length+1,hd,hc.le⟩
    (by intro k; fin_cases k; rfl) (by intro k; fin_cases k; rfl)
    (by intro j hj; cases j with
      | value=>exact (hj 0 rfl).elim
      | addition k=>cases k <;> rfl
      | _=>rfl)
   have e2:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.reset i),putIO v none,tape [] {readStore S i n tail with value:=[]}⟩
    ⟨some (afterField i),default,tape [] {readStore S i n tail with value:=[]}⟩ 1:=⟨1,rfl,le_rfl⟩
   have er:= (by simpa only [afterRead,if_neg hi] using e0 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _)
   have e:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _ := (er.trans e1).trans e2
   apply (by simpa only [fieldResult,if_neg hi] using e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _).mono
   nlinarith only [hl2,hn2,h1]


def fields (x : Input) : Fin 4→Bits
 | 0=>(natBits x.threshold).reverse | 1=>(natBits x.index).reverse
 | 2=>(natBits x.first).reverse | _=>(natBits x.second).reverse
def parsed (x : Input) : Store :=
 {empty with fields:=fields x,left:=x.second.bits,right:=x.threshold.bits}
def compared (x : Input) : Store := {parsed x with left:=[],right:=[]}

attribute [local simp] empty input PellSearchData.encode readStore fieldResult retainStore

theorem parse_call (x : Input) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨some .compareInit,default,tape [] (parsed x)⟩
 (2420*(1+(input x).length)^2) := by
 let N:=(input x).length
 let T3:=natBits x.second
 let T2:=natBits x.first++T3
 let T1:=natBits x.index++T2
 let S0:Store:={empty with reader:=input x}
 let S1:=fieldResult S0 0 x.threshold T1
 let S2:=fieldResult S1 1 x.index T2
 let S3:=fieldResult S2 2 x.first T3
 let S4:=fieldResult S3 3 x.second []
 have e0:=start_call (input x)
 have e1:=field_call 0 x.threshold T1 S0 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp only [N,input,PellSearchData.encode,List.length_append,natBits_length]; omega)
 have e2:=field_call 1 x.index T2 S1 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp only [N,input,PellSearchData.encode,List.length_append,natBits_length]; omega)
 have e3:=field_call 2 x.first T3 S2 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta) (by simp +zetaDelta; omega)
  (by simp only [N,input,PellSearchData.encode,List.length_append,natBits_length]; omega)
 have e4:=field_call 3 x.second [] S3 N
  (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
  (by simp +zetaDelta) (by simp +zetaDelta; omega)
  (by simp only [N,input,PellSearchData.encode,List.length_append,natBits_length]; omega)
 have hfields:S4.fields=fields x := by funext i; fin_cases i <;> simp +zetaDelta [fields]
 have hfinal:S4=parsed x := by
  change Store.mk [] [] [] x.second.bits x.threshold.bits S4.fields [] (fun _=>[]) [] []=_
  rw [hfields]; rfl
 have ee:=(((e0.trans e1).trans e2).trans e3).trans e4
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨some .compareInit,default,tape [] S4⟩
  (20*(1+N)^2+600*(1+N)^2+600*(1+N)^2+600*(1+N)^2+600*(1+N)^2) at ee
 rw [hfinal] at ee
 have he:20*(1+N)^2+600*(1+N)^2+600*(1+N)^2+600*(1+N)^2+600*(1+N)^2=2420*(1+N)^2 := by ring
 exact ee.mono he.le

def compareVar (x : Input) : Local :=
 putCmp (putCmp default (.eq,none,none)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux .eq x.second.bits x.threshold.bits,none,none)

theorem compare_call (x : Input) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .compareInit,default,tape [] (parsed x)⟩
 ⟨some .branch,compareVar x,tape [] (compared x)⟩ (21*(1+(input x).length)^2) := by
 have e0:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .compareInit,default,tape [] (parsed x)⟩
  ⟨some (.compare 0),putCmp default (.eq,none,none),tape [] (parsed x)⟩ 1:=⟨1,rfl,le_rfl⟩
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.complete x.second.bits x.threshold.bits (.eq,none,none)
 have e1:=lift compareCode compareCode_inj Label.compare .branch getCmp putCmp
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.program (fun _=>rfl)
  (putCmp default (.eq,none,none)) (tape [] (parsed x)) (tape [] (compared x))
  _ _ 0 _ _ ⟨ticks,hr,hc⟩
  (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
  (by intro j hj; cases j with
   | cmpLeft=>exact (hj 0 rfl).elim
   | cmpRight=>exact (hj 1 rfl).elim
   | addition k=>cases k <;> rfl
   | _=>rfl)
 have e:=e0.trans e1
 apply e.mono
 have hl:x.second.bits.length+x.threshold.bits.length≤(input x).length := by
  simp only [input,PellSearchData.encode,List.length_append,natBits_length]
  omega
 have hp:=Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 2
 have h1:1≤(1+(input x).length)^2:=Nat.one_le_pow 2 _ (by omega)
 nlinarith only [hp,h1]

theorem branch_call (x : Input) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .branch,compareVar x,tape [] (compared x)⟩
 ⟨some (if x.second<x.threshold then .increment else .pair false default),default,tape [] (compared x)⟩ 1 := by
 have htag : (getCmp (compareVar x)).1=
  if x.second<x.threshold then Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.Tag.lt else if x.threshold<x.second then .gt else .eq := by
  simp only [compareVar,getCmp,putCmp,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.numeric_aux,binaryValue_bits]
 refine ⟨1,?_,?_⟩
 · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,TM2.stepAux,htag]
   split_ifs <;> rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]


def pairResult (S : Store) (w : Bool) (bits : Bits) : Store :=
 {S with fields:=Function.update (Function.update S.fields 2 []) 3 [],pell:=Function.update (fun _=>[]) (if w then PaidPellStep.rawSlot else PaidPellStep.outputSlot) bits}

theorem pair_call (w : Bool) (a b : Bits) (S : Store) (W : ℕ)
 (ha:S.fields 2=a.reverse) (hb:S.fields 3=b.reverse) (hp:S.pell=fun _=>[])
 (hla:a.length≤W) (hlb:b.length≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pair w default),default,tape [] S⟩
 ⟨some (if w then .pell default else .prefix false default),default,tape [] (pairResult S w (a++b).reverse)⟩
 (100*(1+W)^2) := by
 have eh:=PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse
 simp only [←List.reverse_append] at eh
 have e:=lift (pairCode w) (pairCode_inj w) (Label.pair w)
  (if w then .pell default else .prefix false default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl) default
  (tape [] S) (tape [] (pairResult S w (a++b).reverse)) _ _ default default _ eh
  (by intro k; cases k <;> cases w <;> simp [pairCode,tape,ha,hb,hp,PaidFractionMultiplicationAdditionHandoff.state])
  (by intro k; cases k <;> cases w <;> simp [pairCode,pairResult,tape,PaidFractionMultiplicationAdditionHandoff.state])
  (by
   intro j hj
   cases j with
   | field i=>fin_cases i <;> first | exact (hj .first rfl).elim | exact (hj .second rfl).elim | simp [pairResult,tape]
   | pell k=>
     by_cases hk:k=(if w then PaidPellStep.rawSlot else PaidPellStep.outputSlot)
     · subst k; exact (hj .input rfl).elim
     · simp [pairResult,tape,hk,hp]
   | addition k=>cases k <;> rfl
   | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 apply (by simpa only [hdefault] using e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _).mono
 simpa only [List.length_reverse] using PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths a.reverse b.reverse
  (by simpa only [List.length_reverse] using hla) (by simpa only [List.length_reverse] using hlb)

def prefixResult (S : Store) (w : Bool) (bits : Bits) : Store :=
 {S with fields:=Function.update (if w then S.fields else Function.update S.fields 1 []) 0 [],addOut:=if w then [] else S.addOut,headWord:=bits}
theorem prefix_call (w : Bool) (a b : Bits) (S : Store) (W : ℕ)
 (ha:S.fields 0=a.reverse) (hb:(if w then S.addOut else S.fields 1)=b.reverse)
 (ho:S.headWord=[]) (hla:a.length≤W) (hlb:b.length≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.prefix w default),default,tape [] S⟩
 ⟨some (.join default),default,tape [] (prefixResult S w (a++b).reverse)⟩ (100*(1+W)^2) := by
 have eh:=PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse
 simp only [←List.reverse_append] at eh
 have e:=lift (prefixCode w) (prefixCode_inj w) (Label.prefix w) (.join default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl) default
  (tape [] S) (tape [] (prefixResult S w (a++b).reverse)) _ _ default default _ eh
  (by intro k; cases k <;> cases w <;> simp_all [prefixCode,tape,PaidFractionMultiplicationAdditionHandoff.state])
  (by intro k; cases k <;> cases w <;> simp [prefixCode,prefixResult,tape,PaidFractionMultiplicationAdditionHandoff.state])
  (by
   intro j hj
   cases j with
   | field i=>cases w <;> fin_cases i <;>
     first | exact (hj .first rfl).elim | exact (hj .second rfl).elim | simp [prefixResult,tape]
   | prefixOut=>exact (hj .input rfl).elim
   | addition k=>cases w <;> cases k <;>
     first | exact (hj .second rfl).elim | rfl
   | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 apply (by simpa only [hdefault] using e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _).mono
 exact PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths a.reverse b.reverse
  (by simpa only [List.length_reverse] using hla) (by simpa only [List.length_reverse] using hlb)

def joinResult (S : Store) (bits : Bits) : Store :=
 {S with pell:=Function.update S.pell PaidPellStep.outputSlot [],headWord:=[],output:=bits}
theorem join_call (a b : Bits) (S : Store) (W : ℕ)
 (ha:S.headWord=a.reverse) (hb:S.pell PaidPellStep.outputSlot=b.reverse) (ho:S.output=[])
 (hla:a.length≤W) (hlb:b.length≤W) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.join default),default,tape [] S⟩
 ⟨some .done,default,tape [] (joinResult S (a++b).reverse)⟩ (100*(1+W)^2) := by
 have eh:=PaidFractionMultiplicationAdditionHandoff.source_exec a.reverse b.reverse
 simp only [←List.reverse_append] at eh
 have e:=lift joinCode joinCode_inj Label.join .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl) default
  (tape [] S) (tape [] (joinResult S (a++b).reverse)) _ _ default default _ eh
  (by intro k; cases k <;> simp [joinCode,tape,ha,hb,ho,PaidFractionMultiplicationAdditionHandoff.state])
  (by intro k; cases k <;> simp [joinCode,joinResult,tape,PaidFractionMultiplicationAdditionHandoff.state])
  (by
   intro j hj
   cases j with
   | prefixOut=>exact (hj .first rfl).elim
   | output=>exact (hj .input rfl).elim
   | pell k=>
     by_cases hk:k=PaidPellStep.outputSlot
     · subst k; exact (hj .second rfl).elim
     · simp [joinResult,tape,hk]
   | addition k=>cases k <;> rfl
   | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 apply (by simpa only [hdefault] using e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program _ _ _).mono
 exact PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths a.reverse b.reverse
  (by simpa only [List.length_reverse] using hla) (by simpa only [List.length_reverse] using hlb)

theorem increment_call (k : ℕ) (S : Store) (hk:S.fields 1=(natBits k).reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .increment,default,tape [] S⟩
 ⟨some (.addition default),default,tape [] {S with fields:=Function.update S.fields 1 (natBits k++natBits 1).reverse}⟩
 (1+3*(2*(natBits k).length+5)) := by
 refine ⟨1,?_,?_⟩
 · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2
   funext j
   cases j with
   | field i=>
     by_cases hi:i=1
     · subst i; simp [tape,hk,List.reverse_append]
     · simp [tape,hi,hk,List.reverse_append]
   | addition k=>cases k <;> rfl
   | _=>rfl
 · have hc:(natBits 1).length=3:=rfl
   simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,tape,hk,hc]

theorem addition_call (k : ℕ) (S : Store)
 (hk:S.fields 1=(natBits k++natBits 1).reverse) (ho:S.addOut=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.addition default),default,tape [] S⟩
 ⟨some (.pair true default),default,tape [] {S with fields:=Function.update S.fields 1 [],addOut:=(natBits (k+1)).reverse}⟩
 (10000*(1+(natBits k++natBits 1).length)^2) := by
 refine lift addCode addCode_inj Label.addition (.pair true default) getAdd putAdd
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _=>rfl) default
  _ _ _ _ default default _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec k 1) ?_ ?_ ?_
 · intro j; cases j <;> simp [addCode,tape,hk,ho]
 · intro j; cases j <;> simp [addCode,tape,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state]
 · intro j hj
   cases j with
   | field i=>fin_cases i <;> first | exact (hj .raw rfl).elim | simp [tape]
   | addition k=>cases k <;> first | exact (hj .output rfl).elim | rfl
   | _=>rfl

theorem pell_call (a b : ℕ) (S : Store)
 (hp:S.pell=(PaidPellStep.initial a b).stk) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.pell default),default,tape [] S⟩
 ⟨some (.prefix true default),default,tape [] {S with pell:=PaidPellStep.finalState a b}⟩
 (PaidPellStep.budget a b) := by
 refine lift Slot.pell (fun _ _ h=>Slot.pell.inj h) Label.pell (.prefix true default) getPell putPell
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellStep.program (fun _=>rfl) default
  _ _ _ _ default default _ (PaidPellStep.source_exec a b) ?_ ?_ ?_
 · intro k; simpa only [tape,PaidPellStep.initial,TM2.init] using congrFun hp k
 · intro k; rfl
 · intro j hj; cases j with
   | pell k=>exact (hj k rfl).elim
   | addition k=>cases k <;> rfl
   | _=>rfl


theorem tail_exec (x : Input) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 ⟨some (if x.second<x.threshold then .increment else .pair false default),default,tape [] (compared x)⟩
 ⟨none,default,finalState x⟩ (2000000*(1+(input x).length)^2) := by
 let L:=(input x).length
 let u:=1+L
 let W:=8*u
 have hu:1≤u:=by dsimp [u]; omega
 have hQ:(1+W)^2≤81*u^2 := by
  have h:1+W≤9*u:=by dsimp [W]; omega
  have hh:=Nat.pow_le_pow_left h 2
  nlinarith only [hh]
 have h1:1≤u^2:=Nat.one_le_pow 2 u hu
 have hlen:(natBits x.threshold).length+(natBits x.index).length+
  (natBits x.first).length+(natBits x.second).length=L := by
  dsimp [L,input,PellSearchData.encode]
  simp only [List.length_append]
  omega
 have hpellLen:(PaidPellStep.input x.first x.second).length≤L := by
  simp only [PaidPellStep.input,PellRuntimeData.encode,List.length_append]
  omega
 have hpair:(natBits x.first++natBits x.second).length≤W := by simp only [List.length_append]; dsimp [W,u]; omega
 have hT:(natBits x.threshold).length≤W:=by dsimp [W,u]; omega
 have hk:(natBits x.index).length≤W:=by dsimp [W,u]; omega
 have ha:(natBits x.first).length≤W:=by dsimp [W,u]; omega
 have hb:(natBits x.second).length≤W:=by dsimp [W,u]; omega
 have hkn: (natBits (x.index+1)).length≤L+4 := by
  have h:=PaidPellStep.nat_sum_length x.index 1
  have hone:(natBits 1).length=3:=rfl
  rw [hone] at h
  omega
 have hnewpair:(PaidPellStep.target x.first x.second).length≤W := by
  have h:=PaidPellStep.output_length_bound x.first x.second
  dsimp [W,u]
  omega
 by_cases hc:x.second<x.threshold
 · let S0:=compared x
   let S1:Store:={S0 with fields:=Function.update S0.fields 1 (natBits x.index++natBits 1).reverse}
   let S2:Store:={S1 with fields:=Function.update S1.fields 1 [],addOut:=(natBits (x.index+1)).reverse}
   let S3:=pairResult S2 true (natBits x.first++natBits x.second).reverse
   let S4:Store:={S3 with pell:=PaidPellStep.finalState x.first x.second}
   let pre:=natBits x.threshold++natBits (x.index+1)
   let out:=pre++PaidPellStep.target x.first x.second
   let S5:=prefixResult S4 true pre.reverse
   let S6:=joinResult S5 out.reverse
   have e0:=increment_call x.index S0 (by rfl)
   have e1:=addition_call x.index S1 (by simp [S1]) (by rfl)
   have e2:=pair_call true (natBits x.first) (natBits x.second) S2 W
    (by simp [S2,S1,S0,compared,parsed,fields]) (by simp [S2,S1,S0,compared,parsed,fields]) (by rfl) ha hb
   have e3:=pell_call x.first x.second S3 (by rw [PaidPellStep.initial_state]; rfl)
   have e4:=prefix_call true (natBits x.threshold) (natBits (x.index+1)) S4 W
    (by simp [S4,S3,pairResult,S2,S1,S0,compared,parsed,fields]) (by rfl) (by rfl)
    hT (by dsimp [W,u]; omega)
   have e5:=join_call pre (PaidPellStep.target x.first x.second) S5 W
    (by rfl) (PaidPellStep.output x.first x.second) (by rfl)
    (by simp only [pre,List.length_append]; dsimp [W,u]; omega) hnewpair
   have ho:out=PellSearchData.encode (PellSearchData.step x) := by
    rw [PellSearchData.step_of_lt x hc]
    simp only [out,pre,PellSearchData.encode,PaidPellStep.target,PellRuntimeData.encode,PellRuntimeData.step,List.append_assoc]
   have hfields:S6.fields=fun _=>[]:=by
    funext i; fin_cases i <;> simp [S6,joinResult,S5,prefixResult,S4,S3,pairResult,S2,S1]
   have hf:tape [] S6=finalState x := by
    funext j
    cases j with
    | field i=>simp only [tape,finalState,empty]; rw [hfields]
    | pell k=>simp [S6,joinResult,S5,prefixResult,S4,finalState,residual,hc,tape]
    | output=>simpa only [tape,S6,joinResult,finalState] using congrArg List.reverse ho
    | addition k=>cases k <;> rfl
    | _=>rfl
   have e6:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,tape [] S6⟩
    ⟨none,default,tape [] S6⟩ 1:=⟨1,rfl,le_rfl⟩
   have e:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6
   rw [hf] at e
   rw [if_pos hc]
   apply e.mono
   change _≤2000000*u^2
   have hs:1+3*(2*(natBits x.index).length+5)≤22*u^2:=by dsimp [u] at *; nlinarith only [h1,hlen]
   have hadd:10000*(1+(natBits x.index++natBits 1).length)^2≤160000*u^2 := by
    have hone:(natBits 1).length=3:=rfl
    have hh:1+(natBits x.index++natBits 1).length≤4*u := by simp only [List.length_append,hone]; dsimp [u]; omega
    have hh2:=Nat.pow_le_pow_left hh 2
    nlinarith only [hh2]
   have hps:PaidPellStep.budget x.first x.second≤1000000*u^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hpellLen 1) 2)
   nlinarith only [hs,hadd,hps,hQ,h1]
 · let S0:=compared x
   let S1:=pairResult S0 false (natBits x.first++natBits x.second).reverse
   let pre:=natBits x.threshold++natBits x.index
   let out:=pre++(natBits x.first++natBits x.second)
   let S2:=prefixResult S1 false pre.reverse
   let S3:=joinResult S2 out.reverse
   have e0:=pair_call false (natBits x.first) (natBits x.second) S0 W (by rfl) (by rfl) (by rfl) ha hb
   have e1:=prefix_call false (natBits x.threshold) (natBits x.index) S1 W
    (by simp [S1,pairResult,S0,compared,parsed,fields])
    (by simp [S1,pairResult,S0,compared,parsed,fields]) (by rfl) hT hk
   have e2:=join_call pre (natBits x.first++natBits x.second) S2 W
    (by rfl) (by simp [S2,prefixResult,S1,pairResult]) (by rfl)
    (by simp only [pre,List.length_append]; dsimp [W,u]; omega) hpair
   have ho:out=PellSearchData.encode (PellSearchData.step x) := by
    rw [PellSearchData.step_of_crossed x (by omega)]
    simp only [out,pre,PellSearchData.encode,List.append_assoc]
   have hfields:S3.fields=fun _=>[]:=by
    funext i; fin_cases i <;> simp [S3,joinResult,S2,prefixResult,S1,pairResult]
   have hf:tape [] S3=finalState x := by
    funext j
    cases j with
    | field i=>simp only [tape,finalState,empty]; rw [hfields]
    | pell k=>simp [S3,joinResult,S2,prefixResult,S1,pairResult,finalState,residual,hc,tape,Function.update_idem]
    | output=>simpa only [tape,S3,joinResult,finalState] using congrArg List.reverse ho
    | addition k=>cases k <;> rfl
    | _=>rfl
   have e3:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,tape [] S3⟩
    ⟨none,default,tape [] S3⟩ 1:=⟨1,rfl,le_rfl⟩
   have e:=((e0.trans e1).trans e2).trans e3
   rw [hf] at e
   rw [if_neg hc]
   apply e.mono
   change _≤2000000*u^2
   nlinarith only [hQ,h1]

theorem source_exec (x : Input) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x) ⟨none,default,finalState x⟩ (budget x) := by
 have e:=(((parse_call x).trans (compare_call x)).trans (branch_call x)).trans (tail_exec x)
 apply e.mono
 have h1:1≤(1+(input x).length)^2:=Nat.one_le_pow 2 _ (by omega)
 unfold budget
 omega
theorem output (x : Input) : finalState x outputSlot=(PellSearchData.encode (PellSearchData.step x)).reverse:=rfl


theorem step_length_bound (x : Input) :
 (PellSearchData.encode (PellSearchData.step x)).length≤10*(1+(PellSearchData.encode x).length) := by
 unfold PellSearchData.step
 split_ifs
 · omega
 · have hi:=PaidPellStep.nat_sum_length x.index 1
   have hp:=PaidPellStep.output_length_bound x.first x.second
   have hone:(natBits 1).length=3:=rfl
   rw [hone] at hi
   simp only [PaidPellStep.target,PaidPellStep.input,PellRuntimeData.encode,PellRuntimeData.step,List.length_append] at hp
   simp only [PellSearchData.encode,List.length_append]
   omega

def rawCoefficient (R : ℕ) : ℕ :=
 1+10000000+41*121+R*((10000000+1)^2+3*(10000000+1)+3)+2
private theorem raw_budget_bound (x : Input) :
 PaidResidualCompiler.rawBudget (K:=Slot) (input x) (PellSearchData.encode (PellSearchData.step x)) (budget x)≤
 rawCoefficient (Fintype.card Slot)*(1+(input x).length)^4 := by
 let u:=1+(input x).length
 have hu:1≤u:=by dsimp [u]; omega
 have h24:u^2≤u^4:=Nat.pow_le_pow_right hu (by decide : 2≤4)
 have h14:1≤u^4:=Nat.one_le_pow 4 u hu
 have h12:u≤u^2:=Nat.le_pow (by decide)
 have hn:(input x).length≤u^2:= (by dsimp [u]; omega : (input x).length≤u).trans h12
 have hs:(input x).length+budget x≤(10000000+1)*u^2 := by
  change (input x).length+10000000*u^2≤_
  omega
 have hs2:((input x).length+budget x)^2≤(10000000+1)^2*u^4:=by
  have hh:=Nat.mul_le_mul hs hs
  nlinarith only [hh]
 have hs4:=hs.trans (Nat.mul_le_mul_left (10000000+1) h24)
 have ho:1+(PellSearchData.encode (PellSearchData.step x)).length≤11*u:=by
  have h:=step_length_bound x
  change (PellSearchData.encode (PellSearchData.step x)).length≤10*u at h
  omega
 have ho2:(1+(PellSearchData.encode (PellSearchData.step x)).length)^2≤121*u^4:=by
  have hh:=Nat.pow_le_pow_left ho 2
  have he:(11*u)^2=121*u^2:=by ring
  rw [he] at hh
  exact hh.trans (Nat.mul_le_mul_left 121 h24)
 have hc:((input x).length+budget x)^2+3*((input x).length+budget x)+3≤
  ((10000000+1)^2+3*(10000000+1)+3)*u^4:=by nlinarith only [hs2,hs4,h14]
 have hcm:=Nat.mul_le_mul_left (Fintype.card Slot) hc
 have hb:budget x≤10000000*u^4:=Nat.mul_le_mul_left 10000000 h24
 unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
 change u^2+(10000000*u^2+40*(1+(PellSearchData.encode (PellSearchData.step x)).length)^2+
  Fintype.card Slot*(((input x).length+budget x)^2+3*((input x).length+budget x)+3)+2)+
  (1+(PellSearchData.encode (PellSearchData.step x)).length)^2≤
  (1+10000000+41*121+Fintype.card Slot*((10000000+1)^2+3*(10000000+1)+3)+2)*u^4
 nlinarith only [h24,ho2,hcm,hb,h14]

/-- One fixed raw machine compares actual runtime fields and executes the
original stuttering/advancing transition, then physically erases all residue. -/
theorem raw_step :
 ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<H ∧
 ∀ x : PellSearchData.State,
 Runs M (PellSearchData.encode x) (PellSearchData.encode (PellSearchData.step x))
  (H*(1+(PellSearchData.encode x).length)^4) (H*(1+(PellSearchData.encode x).length)^4) := by
 obtain ⟨q,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨q,C*rawCoefficient (Fintype.card Slot),M,Nat.mul_pos hC (by unfold rawCoefficient; omega),?_⟩
 intro x
 have h:=hM (input x) (PellSearchData.encode (PellSearchData.step x)) (budget x) default (finalState x)
  (source_exec x) (output x)
 have hf:=Nat.mul_le_mul_left C (raw_budget_bound x)
 have he:C*(rawCoefficient (Fintype.card Slot)*(1+(input x).length)^4)=
  C*rawCoefficient (Fintype.card Slot)*(1+(input x).length)^4:=by ring
 exact runs_mono h (hf.trans_eq he) (hf.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchStep

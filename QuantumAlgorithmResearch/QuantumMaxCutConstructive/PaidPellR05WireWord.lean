import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05Word
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Produce original R05 records for a runtime wire. Every gate block is
assembled by actual readonly copying of the original wire codec between
physically written fixed fields. Repetition and the list header are paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWord
open FixedGateExecution
abbrev codes := PaidPellR05Word.codes
abbrev repeated := PaidPellR05Word.repeated

def word {n : ℕ} (w : Fin n) (a b c : ℕ) : List (LocalGate n) := LocalMacroCompiler.onWire w (codes a b c)
def gateRecord (wire : Bits) (i : Fin 3) : Bits := natBits (if i=1 then 0 else 2) ++ (wire ++ natBits 0)
def body (wire : Bits) (a b c : ℕ) : Bits := repeated a (gateRecord wire 0) ++
 (repeated b (gateRecord wire 1) ++ repeated c (gateRecord wire 2))
def outputWord (wire : Bits) (a b c : ℕ) := natBits (a+b+c) ++ body wire a b c
def output (w a b c : ℕ) := outputWord (natBits w) a b c
def countInput := PaidPellR05Word.input
def input (w a b c : ℕ) := natBits w ++ countInput a b c

theorem word_length {n : ℕ} (w : Fin n) (a b c : ℕ) : (word w a b c).length=a+b+c := by
 simp [word,LocalMacroCompiler.onWire,codes,PaidPellR05Word.codes,Nat.add_assoc]
private theorem flat_record {n : ℕ} (w : Fin n) (m : ℕ) (op : OneQubitOpcode) :
 (List.replicate m (FiniteAlgorithmContract.rawGate (Sum.inl (op,w) : LocalGate n))).flatMap
  FiniteAlgorithmContract.rawGateCodec.encode =
 repeated m (natBits (FiniteAlgorithmContract.opcodeNumber op) ++ (natBits w.val ++ natBits 0)) := by
 induction m with
 | zero=>rfl
 | succ m ih=>simp only [List.replicate_succ,List.flatMap_cons,repeated,PaidPellR05Word.repeated,List.flatten_cons] at ih ⊢
              rw [ih];rfl
theorem output_eq_wordBits {n : ℕ} (w : Fin n) (a b c : ℕ) :
 output w.val a b c=FiniteAlgorithmContract.wordBits (word w a b c) := by
 unfold FiniteAlgorithmContract.wordBits FiniteAlgorithmContract.rawWordCodec Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list
 simp only [List.length_map,word_length]
 unfold word LocalMacroCompiler.onWire codes PaidPellR05Word.codes
 simp only [List.map_append,List.map_replicate,List.flatMap_append]
 rw [flat_record,flat_record,flat_record]
 rfl

inductive Slot where
 | wire | raw | reader | markers | payload | counter | temporary | discard
 | copyTemp | copyForward | copyCounter | block | body | tally | count | countTemp | countMarkers | header
 | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Stage where
 | wireRead | wireDrain
 | read (i : Fin 3) | copy (i : Fin 3) | seed (i : Fin 3) (tally : Bool)
 | length | emit | hand | done
 deriving DecidableEq,Fintype
inductive Label where
 | wireRead (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label) | wireDrain (l : Fin 1)
 | wireCopy (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label) | tag (i : Fin 3)
 | start (l : Fin 1) | read (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
 | copy (i : Fin 3) (l : PaidWordCopy.Label) | seed (i : Fin 3) (tally : Bool)
 | repeat (i : Fin 3) (tally : Bool) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Label)
 | length (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.Label) | emit (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
 | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | reset (s : Stage) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Local × Symbol)
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .hand .input

def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (w,v.2)
def getRepeat (v : Local) := v.2.1
def putRepeat (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def entry : Stage→Label
 | .wireRead=>.wireRead (.read .unary) | .wireDrain=>.wireDrain 0
 | .read i=>.read i (.read .unary) | .copy i=>.copy i default | .seed i t=>.seed i t
 | .length=>.length .count | .emit=>.emit .count | .hand=>.hand default | .done=>.done
def nextRead (i : Fin 3) : Stage := if h:i.val+1<3 then .read ⟨i.val+1,h⟩ else .length
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
 | .reader=>.reader | .markers=>.markers | .payload=>.payload
 | .value=>.counter | .temporary=>.temporary | .output=>.discard
def wireReadCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot | .output=>.wire | k=>readCode k
def wireCode : Fin 3→Slot | 0=>.wire | 1=>.temporary | _=>.block
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.counter | .temporary=>.copyTemp | .forward=>.copyForward | .output=>.copyCounter
def repeatCode (t : Bool) : Fin 4→Slot
 | 0=>if t then .copyCounter else .counter | 1=>.temporary | 2=>.block | _=>if t then .tally else .body
def lengthCode : Fin 4→Slot | 0=>.count | 1=>.countTemp | 2=>.countMarkers | _=>.tally
def emitCode : Fin 3→Slot | 0=>.count | 1=>.countTemp | _=>.header
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot | .first=>.header | .second=>.body | k=>.hand k
def block (wire : Bits) (i : Fin 3) (t : Bool) : Bits := if t then [false] else gateRecord wire i

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.reset .wireRead) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .wireRead l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt wireReadCode Label.wireRead (.reset .wireDrain) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .wireDrain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>Slot.counter) Label.wireDrain (.reset (.read 0)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .wireCopy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt wireCode (Label.wireCopy i) (.tag i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .tag i=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .block (natBits (if i=1 then 0 else 2)).reverse (.goto (fun _=>.repeat i false (.counter .borrow)))
 | .read i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode (Label.read i) (.reset (.copy i)) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode (Label.copy i) (.reset (.seed i false)) getIO putIO (PaidWordCopy.program l)
 | .seed i t=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .block [false] (.goto (fun _=>if t then .repeat i true (.counter .borrow) else .wireCopy i .emit))
 | .repeat i t l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (repeatCode t) (Label.repeat i t)
    (.reset (if t then nextRead i else .seed i true)) getRepeat putRepeat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program l)
 | .length l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt lengthCode Label.length (.reset .emit) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program l)
 | .emit l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit (.reset .hand) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .hand l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand (.reset .done) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .reset s=>.load (fun _=>default) (.goto (fun _=>entry s))
 | .done=>.load (fun _=>default) .halt

def state (wire : Bits) (raw reader counter copied discard block body tally count markers header out : Bits) : Slot→Bits
 | .wire=>wire.reverse | .raw=>raw | .reader=>reader | .counter=>counter | .copyCounter=>copied
 | .discard=>discard | .block=>block | .body=>body | .tally=>tally
 | .count=>count | .countMarkers=>markers | .header=>header | .hand .input=>out | _=>[]
def initial (w a b c : ℕ) : Config := TM2.init rawSlot (input w a b c).reverse

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp M program hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc
private theorem startCode_injective : Function.Injective startCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem readCode_injective : Function.Injective readCode := by
 intro a b h;cases a <;> cases b <;> simp_all [readCode]
private theorem copyCode_injective : Function.Injective copyCode := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem repeatCode_injective (t : Bool) : Function.Injective (repeatCode t) := by
 intro a b h;cases t <;> fin_cases a <;> fin_cases b <;> simp_all [repeatCode]
private theorem lengthCode_injective : Function.Injective lengthCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [lengthCode]
private theorem emitCode_injective : Function.Injective emitCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [emitCode]
private theorem handCode_injective : Function.Injective handCode := by
 intro a b h;cases a <;> cases b <;> simp_all [handCode]

theorem reset_call (s : Stage) (v : Local) (S : Slot→Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.reset s),v,S⟩ ⟨some (entry s),default,S⟩ 1 := ⟨1,rfl,le_rfl⟩

private theorem wireReadCode_injective : Function.Injective wireReadCode := by
 intro a b h;cases a <;> cases b <;> simp_all [wireReadCode,readCode]
private theorem wireCode_injective : Function.Injective wireCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [wireCode]

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some (entry .wireRead),default,state [] [] bits [] [] [] [] [] [] [] [] [] []⟩
  (20*(1+bits.length)^2+1) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state [] bits.reverse [] [] [] [] [] [] [] [] [] [] []⟩ := by
  unfold TM2.init;congr 1;funext k;cases k with
   | hand j=>cases j <;> simp [state,rawSlot]
   | _=>simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.start 0),default,state [] bits.reverse [] [] [] [] [] [] [] [] [] [] []⟩
  ⟨some (.reset .wireRead),default,state [] [] bits [] [] [] [] [] [] [] [] [] []⟩
  (20*(1+bits.length)^2) := by
  refine lift startCode startCode_injective Label.start (.reset .wireRead) getIO putIO
   (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
   default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k;fin_cases k <;> rfl
  · intro k;fin_cases k <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | (rename_i k;cases k <;> rfl)
 exact e.trans (reset_call _ _ _)

def readFee (n : ℕ) (tail discard : Bits) := 500*(1+(natBits n++tail).length+discard.length)^2+1
theorem read_call (wire : Bits) (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.read i)),default,state wire [] (natBits n++tail) [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (.copy i)),default,state wire [] tail n.bits [] ((natBits n).reverse++discard) [] body tally [] [] [] []⟩
  (readFee n tail discard) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail discard (getRead default)
 have e := lift readCode readCode_injective (Label.read i) (.reset (.copy i)) getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default
  (state wire [] (natBits n++tail) [] [] discard [] body tally [] [] [] [])
  (state wire [] tail n.bits [] ((natBits n).reverse++discard) [] body tally [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def copyFee (n : ℕ) := PaidWordCopy.budget n.bits.reverse+1
theorem copy_call (wire : Bits) (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.copy i)),default,state wire [] tail n.bits [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (.seed i false)),default,state wire [] tail n.bits n.bits discard [] body tally [] [] [] []⟩
  (copyFee n) := by
 have e0:=PaidWordCopy.source_exec n.bits.reverse
 simp only [PaidWordCopy.initial,PaidWordCopy.finalState,List.reverse_reverse] at e0
 have e:=lift copyCode copyCode_injective (Label.copy i) (.reset (.seed i false)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default
  (state wire [] tail n.bits [] discard [] body tally [] [] [] [])
  (state wire [] tail n.bits n.bits discard [] body tally [] [] [] [])
  _ _ _ _ _ e0
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj .source rfl).elim | exact (hj .output rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def seedFee (wire : Bits) (i : Fin 3) (t : Bool) : ℕ :=
 if t then 4 else 4+(wire.length*(5*wire.length+14)+7)+
  ((natBits (if i=1 then 0 else 2)).length*(2*(wire.length+1)+(natBits (if i=1 then 0 else 2)).length+2)+1)

def repeatFee (n : ℕ) (bits out : Bits) :=
 20*(n+1)*(1+n.bits.length)^2+50*(n+1)*(1+bits.length+out.length+n*bits.length)^2+1

theorem repeat_body_call (wire : Bits) (i : Fin 3) (n : ℕ) (tail copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.repeat i false (.counter .borrow)),default,state wire [] tail n.bits copied discard (gateRecord wire i) body tally [] [] [] []⟩
  ⟨some (entry (.seed i true)),default,state wire [] tail [] copied discard []
    ((repeated n (gateRecord wire i)).reverse++body) tally [] [] [] []⟩
  (repeatFee n (gateRecord wire i) body) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.complete n n.bits (gateRecord wire i) body (getRepeat default) (binaryValue_bits n)
 have e:=lift (repeatCode false) (repeatCode_injective false) (Label.repeat i false)
  (.reset (.seed i true)) getRepeat putRepeat
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program (fun _=>rfl)
  default
  (state wire [] tail n.bits copied discard (gateRecord wire i) body tally [] [] [] [])
  (state wire [] tail [] copied discard [] ((repeated n (gateRecord wire i)).reverse++body) tally [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

private theorem repeat_false (n : ℕ) : repeated n [false]=List.replicate n false := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [repeated,PaidPellR05Word.repeated,List.replicate_succ] at ih ⊢

theorem repeat_tally_call (wire : Bits) (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.repeat i true (.counter .borrow)),default,state wire [] tail [] n.bits discard [false] body tally [] [] [] []⟩
  ⟨some (entry (nextRead i)),default,state wire [] tail [] [] discard [] body
    (List.replicate n false++tally) [] [] [] []⟩
  (repeatFee n [false] tally) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.complete n n.bits [false] tally (getRepeat default) (binaryValue_bits n)
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun _ _ _=some ⟨none,_,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] [] ((repeated n [false]).reverse++tally)⟩ at hr
 rw [repeat_false,List.reverse_replicate] at hr
 have e:=lift (repeatCode true) (repeatCode_injective true) (Label.repeat i true)
  (.reset (nextRead i)) getRepeat putRepeat
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program (fun _=>rfl)
  default
  (state wire [] tail [] n.bits discard [false] body tally [] [] [] [])
  (state wire [] tail [] [] discard [] body (List.replicate n false++tally) [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

theorem wire_read_call (w : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .wireRead),default,state [] [] (natBits w++tail) [] [] [] [] [] [] [] [] [] []⟩
  ⟨some (entry .wireDrain),default,state (natBits w) [] tail w.bits [] [] [] [] [] [] [] [] []⟩
  (readFee w tail []) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete w tail [] (getRead default)
 simp only [List.append_nil] at hr
 have e:=lift wireReadCode wireReadCode_injective Label.wireRead (.reset .wireDrain) getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default
  (state [] [] (natBits w++tail) [] [] [] [] [] [] [] [] [] [])
  (state (natBits w) [] tail w.bits [] [] [] [] [] [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def wireDrainFee (w : ℕ) := w.bits.length^2+3*w.bits.length+3+1
theorem wire_drain_call (w : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .wireDrain),default,state (natBits w) [] tail w.bits [] [] [] [] [] [] [] [] []⟩
  ⟨some (entry (.read 0)),default,state (natBits w) [] tail [] [] [] [] [] [] [] [] [] []⟩
  (wireDrainFee w) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run w.bits (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock w.bits (getIO default)
 have e:=lift (fun _ : Fin 1=>Slot.counter) (fun _ _ _=>Subsingleton.elim _ _) Label.wireDrain
  (.reset (.read 0)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl)
  default
  (state (natBits w) [] tail w.bits [] [] [] [] [] [] [] [] [])
  (state (natBits w) [] tail [] [] [] [] [] [] [] [] [] [])
  _ _ _ _ _ ⟨w.bits.length+1,hr,hc.le⟩
  (by intro k;fin_cases k;rfl) (by intro k;fin_cases k;rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

theorem seed_prefix_call (wire : Bits) (i : Fin 3) (t : Bool) (tail counter copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.seed i t)),default,state wire [] tail counter copied discard [] body tally [] [] [] []⟩
  ⟨some (if t then .repeat i true (.counter .borrow) else .wireCopy i .emit),default,
    state wire [] tail counter copied discard [false] body tally [] [] [] []⟩ 4 := by
 refine ⟨1,?_,?_⟩
 · simp only [entry,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k with
   | hand j=>cases j <;> simp [state]
   | _=>simp [state]
 · simp [entry,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state]

theorem wire_copy_call (wire : Bits) (i : Fin 3) (tail counter copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.wireCopy i .emit),default,state wire [] tail counter copied discard [false] body tally [] [] [] []⟩
  ⟨some (.tag i),default,state wire [] tail counter copied discard (wire++[false]) body tally [] [] [] []⟩
  (wire.length*(5*wire.length+14)+7) := by
 obtain ⟨hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete wire.reverse [false] (getIO default)
 simp only [List.reverse_reverse,List.length_reverse,List.length_singleton] at hr hc
 have e:=lift wireCode wireCode_injective (Label.wireCopy i) (.tag i) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _=>rfl)
  default
  (state wire [] tail counter copied discard [false] body tally [] [] [] [])
  (state wire [] tail counter copied discard (wire++[false]) body tally [] [] [] [])
  _ _ _ _ _ ⟨2*wire.length+3,hr,hc.le⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e

def tagFee (wire : Bits) (i : Fin 3) :=
 (natBits (if i=1 then 0 else 2)).length*(2*(wire.length+1)+(natBits (if i=1 then 0 else 2)).length+2)+1
theorem tag_call (wire : Bits) (i : Fin 3) (tail counter copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.tag i),default,state wire [] tail counter copied discard (wire++[false]) body tally [] [] [] []⟩
  ⟨some (.repeat i false (.counter .borrow)),default,state wire [] tail counter copied discard (gateRecord wire i) body tally [] [] [] []⟩
  (tagFee wire i) := by
 have hzero : natBits 0=[false] := rfl
 refine ⟨1,?_,?_⟩
 · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux,List.reverse_reverse]
   congr 2;funext k;cases k with
   | hand j=>cases j <;> simp [state]
   | _=>simp [state,gateRecord,hzero]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,tagFee]
   omega

theorem seed_call (wire : Bits) (i : Fin 3) (t : Bool) (tail counter copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.seed i t)),default,state wire [] tail counter copied discard [] body tally [] [] [] []⟩
  ⟨some (.repeat i t (.counter .borrow)),default,state wire [] tail counter copied discard (block wire i t) body tally [] [] [] []⟩
  (seedFee wire i t) := by
 cases t with
 | false=>exact (((seed_prefix_call wire i false tail counter copied discard body tally).trans
    (wire_copy_call wire i tail counter copied discard body tally)).trans
    (tag_call wire i tail counter copied discard body tally))
 | true=>exact seed_prefix_call wire i true tail counter copied discard body tally

def phaseFee (wire : Bits) (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :=
 readFee n tail discard+copyFee n+seedFee wire i false+repeatFee n (gateRecord wire i) body+
 seedFee wire i true+repeatFee n [false] tally

theorem phase_exec (wire : Bits) (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.read i)),default,state wire [] (natBits n++tail) [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (nextRead i)),default,state wire [] tail [] [] ((natBits n).reverse++discard) []
   ((repeated n (gateRecord wire i)).reverse++body) (List.replicate n false++tally) [] [] [] []⟩
  (phaseFee wire i n tail discard body tally) := by
 exact ((((read_call wire i n tail discard body tally).trans
  (copy_call wire i n tail ((natBits n).reverse++discard) body tally)).trans
  (seed_call wire i false tail n.bits n.bits ((natBits n).reverse++discard) body tally)).trans
  (repeat_body_call wire i n tail n.bits ((natBits n).reverse++discard) body tally)).trans
  ((seed_call wire i true tail [] n.bits ((natBits n).reverse++discard)
   ((repeated n (gateRecord wire i)).reverse++body) tally).trans
   (repeat_tally_call wire i n tail ((natBits n).reverse++discard)
    ((repeated n (gateRecord wire i)).reverse++body) tally)) |>.mono (by simp [phaseFee];omega)

def lengthFee (m : ℕ) := 100*(m+1)*(1+2*m)^2+1
theorem length_call (wire : Bits) (discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .length),default,state wire [] [] [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry .emit),default,state wire [] [] [] [] discard [] body [] tally.length.bits
    (List.replicate tally.length true) [] []⟩ (lengthFee tally.length) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 tally [] (getIO default)
 simp only [Nat.zero_add,List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e:=lift lengthCode lengthCode_injective Label.length (.reset .emit) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program (fun _=>rfl)
  default
  (state wire [] [] [] [] discard [] body tally [] [] [] [])
  (state wire [] [] [] [] discard [] body [] tally.length.bits (List.replicate tally.length true) [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def emitFee (m : ℕ) := 100*(1+m.bits.length)^2+1
theorem emit_call (wire : Bits) (m : ℕ) (discard body : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .emit),default,state wire [] [] [] [] discard [] body [] m.bits (List.replicate m true) [] []⟩
  ⟨some (entry .hand),default,state wire [] [] [] [] discard [] body [] m.bits
    (List.replicate m true) (natBits m).reverse []⟩ (emitFee m) := by
 obtain ⟨hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete m [] (getIO default)
 simp only [List.append_nil,List.length_nil] at hr hc
 have e:=lift emitCode emitCode_injective Label.emit (.reset .hand) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _=>rfl)
  default
  (state wire [] [] [] [] discard [] body [] m.bits (List.replicate m true) [] [])
  (state wire [] [] [] [] discard [] body [] m.bits (List.replicate m true) (natBits m).reverse [])
  _ _ _ _ (100*(1+m.bits.length)^2)
  ⟨4*m.bits.length+5,hr,hc.le.trans (by nlinarith)⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim |
      (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def handFee (header body : Bits) := PaidFractionMultiplicationAdditionHandoff.handoffBudget header body+1
theorem hand_call (wire : Bits) (discard body count markers header : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .hand),default,state wire [] [] [] [] discard [] body [] count markers header []⟩
  ⟨some (entry .done),default,state wire [] [] [] [] discard [] [] [] count markers [] (body++header)⟩
  (handFee header body) := by
 have e:=lift handCode handCode_injective Label.hand (.reset .done) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  default
  (state wire [] [] [] [] discard [] body [] count markers header [])
  (state wire [] [] [] [] discard [] [] [] count markers [] (body++header))
  _ _ _ _ _ (PaidFractionMultiplicationAdditionHandoff.source_exec header body)
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j with
    | hand k=>cases k <;> first | rfl | exact (hj .input rfl).elim
    | _=>first | rfl | exact (hj .first rfl).elim | exact (hj .second rfl).elim)
 exact e.trans (reset_call _ _ _)

def gateCount (a b c : ℕ) : ℕ := a+b+c
def discardWord (a b c : ℕ) : Bits := (countInput a b c).reverse
def finalState (wire : Bits) (a b c : ℕ) : Slot→Bits := state wire [] [] [] [] (discardWord a b c) [] [] []
 (gateCount a b c).bits (List.replicate (gateCount a b c) true) [] (outputWord wire a b c).reverse

def bodyBudget (wire : Bits) (a b c : ℕ) : ℕ :=
phaseFee wire 0 a (natBits b++natBits c) [] [] []+
 phaseFee wire 1 b (natBits c) (natBits a).reverse (repeated a (gateRecord wire 0)).reverse (List.replicate a false)+
 phaseFee wire 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord wire 1)).reverse++(repeated a (gateRecord wire 0)).reverse)
  (List.replicate b false++List.replicate a false)+
 lengthFee (gateCount a b c)+emitFee (gateCount a b c)+
 handFee (natBits (gateCount a b c)).reverse (body wire a b c).reverse+1


def budget (w a b c : ℕ) : ℕ :=
 20*(1+(input w a b c).length)^2+1+
 readFee w (countInput a b c) []+wireDrainFee w+bodyBudget (natBits w) a b c

theorem body_exec (wire : Bits) (a b c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.read 0)),default,state wire [] (countInput a b c) [] [] [] [] [] [] [] [] [] []⟩
  ⟨none,default,finalState wire a b c⟩ (bodyBudget wire a b c) := by
 have e1:=phase_exec wire 0 a (natBits b++natBits c) [] [] []
 have e2:=phase_exec wire 1 b (natBits c) (natBits a).reverse
  (repeated a (gateRecord wire 0)).reverse (List.replicate a false)
 have e3:=phase_exec wire 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord wire 1)).reverse++(repeated a (gateRecord wire 0)).reverse)
  (List.replicate b false++List.replicate a false)
 simp only [List.append_nil] at e1 e2 e3
 -- The tally order is immaterial because every tally bit is false.
 have ht : List.replicate c false++(List.replicate b false++List.replicate a false)=
  List.replicate (gateCount a b c) false := by
  rw [←List.replicate_add,←List.replicate_add]
  congr 1;unfold gateCount;omega
 have hb : (repeated c (gateRecord wire 2)).reverse++
  ((repeated b (gateRecord wire 1)).reverse++(repeated a (gateRecord wire 0)).reverse)=(body wire a b c).reverse := by
  simp only [body,List.reverse_append,List.append_assoc]
 have hd : (natBits c).reverse++((natBits b).reverse++(natBits a).reverse)=discardWord a b c := by
  simp only [discardWord,countInput,PaidPellR05Word.input,List.reverse_append,List.append_assoc]
 rw [ht,hb,hd] at e3
 have ep:=(e1.trans e2).trans e3
 have e4:=length_call wire (discardWord a b c) (body wire a b c).reverse (List.replicate (gateCount a b c) false)
 simp only [List.length_replicate] at e4
 have e5:=emit_call wire (gateCount a b c) (discardWord a b c) (body wire a b c).reverse
 have e6:=hand_call wire (discardWord a b c) (body wire a b c).reverse (gateCount a b c).bits
  (List.replicate (gateCount a b c) true) (natBits (gateCount a b c)).reverse
 have hf : (body wire a b c).reverse++(natBits (gateCount a b c)).reverse=(outputWord wire a b c).reverse := by
  simp only [outputWord,gateCount,List.reverse_append]
 rw [hf] at e6
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (entry .done),default,finalState wire a b c⟩
  ⟨none,default,finalState wire a b c⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=(((ep.trans e4).trans e5).trans e6).trans ed
 exact ee

theorem source_exec (w a b c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial w a b c)
  ⟨none,default,finalState (natBits w) a b c⟩ (budget w a b c) := by
 have e0:=start_call (input w a b c)
 have e1:=wire_read_call w (countInput a b c)
 have e2:=wire_drain_call w (countInput a b c)
 have e3:=body_exec (natBits w) a b c
 exact ((e0.trans e1).trans e2).trans e3

theorem output_state (w a b c : ℕ) : finalState (natBits w) a b c outputSlot=(output w a b c).reverse := rfl

def sizeBudget (w a b c : ℕ) := PaidResidualCompiler.rawBudget (K:=Slot) (input w a b c) (output w a b c) (budget w a b c)
theorem raw_wire_word :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
  ∀ (n : ℕ) (w : Fin n) a b c, Runs M (input w.val a b c) (FiniteAlgorithmContract.wordBits (word w a b c))
   (coef*sizeBudget w.val a b c) (coef*sizeBudget w.val a b c) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨states,coef,M,hcoef,?_⟩
 intro n w a b c
 rw [←output_eq_wordBits]
 exact hM _ _ _ default _ (source_exec w.val a b c) (output_state w.val a b c)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWord

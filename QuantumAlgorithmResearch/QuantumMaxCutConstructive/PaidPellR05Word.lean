import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Generate the original R05 list codec from three runtime repetition counts.
The stages parse the actual three canonical fields, copy each binary counter,
repeat fixed gate records and tally one physical bit per emitted gate. The
header is constructed from that tally by LengthCounter and NatEmit. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05Word
open FixedGateExecution

def codes (a b c : ℕ) : List OneQubitOpcode :=
 List.replicate a .rz ++ (List.replicate b .ry ++ List.replicate c .rz)
def word (a b c : ℕ) : List (LocalGate 1) := LocalMacroCompiler.onWire 0 (codes a b c)
def gateRecord (i : Fin 3) : Bits := natBits (if i=1 then 0 else 2) ++ (natBits 0 ++ natBits 0)
def repeated (n : ℕ) (bits : Bits) : Bits := (List.replicate n bits).flatten
def body (a b c : ℕ) : Bits := repeated a (gateRecord 0) ++
 (repeated b (gateRecord 1) ++ repeated c (gateRecord 2))
def output (a b c : ℕ) : Bits := natBits (a+b+c) ++ body a b c
def input (a b c : ℕ) : Bits := natBits a ++ (natBits b ++ natBits c)

theorem word_length (a b c : ℕ) : (word a b c).length=a+b+c := by
 simp [word,LocalMacroCompiler.onWire,codes,Nat.add_assoc]
private theorem flat_record (n : ℕ) (op : OneQubitOpcode) :
 (List.replicate n (FiniteAlgorithmContract.rawGate (Sum.inl (op,(0:Fin 1)) : LocalGate 1))).flatMap
  FiniteAlgorithmContract.rawGateCodec.encode =
 repeated n (natBits (FiniteAlgorithmContract.opcodeNumber op) ++ (natBits 0 ++ natBits 0)) := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [List.replicate_succ,List.flatMap_cons,repeated,List.flatten_cons] at ih ⊢
              rw [ih];rfl
theorem output_eq_wordBits (a b c : ℕ) : output a b c=FiniteAlgorithmContract.wordBits (word a b c) := by
 unfold FiniteAlgorithmContract.wordBits FiniteAlgorithmContract.rawWordCodec Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list
 simp only [List.length_map,word_length]
 unfold word LocalMacroCompiler.onWire codes
 simp only [List.map_append,List.map_replicate,List.flatMap_append ]
 rw [flat_record,flat_record,flat_record]
 rfl

theorem body_length (a b c : ℕ) : (body a b c).length=7*a+3*b+7*c := by
 have h (n : ℕ) (bits : Bits) : (repeated n bits).length=n*bits.length := by
  induction n with
  | zero=>simp [repeated]
  | succ n ih=>simpa only [repeated,List.replicate_succ,List.flatten_cons,List.length_append,Nat.succ_mul,Nat.add_comm] using congrArg (bits.length+·) ih
 simp only [body,List.length_append,h]
 have h0 : (gateRecord 0).length=7 := rfl
 have h1 : (gateRecord 1).length=3 := rfl
 have h2 : (gateRecord 2).length=7 := rfl
 rw [h0,h1,h2];omega

inductive Slot where
 | raw | reader | markers | payload | counter | temporary | discard
 | copyTemp | copyForward | copyCounter | block | body | tally | count | countTemp | countMarkers | header
 | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Stage where
 | read (i : Fin 3) | copy (i : Fin 3) | seed (i : Fin 3) (tally : Bool)
 | length | emit | hand | done
 deriving DecidableEq,Fintype
inductive Label where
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
 | .read i=>.read i (.read .unary) | .copy i=>.copy i default | .seed i t=>.seed i t
 | .length=>.length .count | .emit=>.emit .count | .hand=>.hand default | .done=>.done
def nextRead (i : Fin 3) : Stage := if h:i.val+1<3 then .read ⟨i.val+1,h⟩ else .length
def startCode : Fin 2→Slot | 0=>.raw | _=>.reader
def readCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot→Slot
 | .reader=>.reader | .markers=>.markers | .payload=>.payload
 | .value=>.counter | .temporary=>.temporary | .output=>.discard
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.counter | .temporary=>.copyTemp | .forward=>.copyForward | .output=>.copyCounter
def repeatCode (t : Bool) : Fin 4→Slot
 | 0=>if t then .copyCounter else .counter | 1=>.temporary | 2=>.block | _=>if t then .tally else .body
def lengthCode : Fin 4→Slot | 0=>.count | 1=>.countTemp | 2=>.countMarkers | _=>.tally
def emitCode : Fin 3→Slot | 0=>.count | 1=>.countTemp | _=>.header
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot | .first=>.header | .second=>.body | k=>.hand k
def block (i : Fin 3) (t : Bool) : Bits := if t then [false] else gateRecord i

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.reset (.read 0)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode (Label.read i) (.reset (.copy i)) getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode (Label.copy i) (.reset (.seed i false)) getIO putIO (PaidWordCopy.program l)
 | .seed i t=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .block (block i t).reverse (.goto (fun _=>.repeat i t (.counter .borrow)))
 | .repeat i t l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (repeatCode t) (Label.repeat i t)
    (.reset (if t then nextRead i else .seed i true)) getRepeat putRepeat (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program l)
 | .length l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt lengthCode Label.length (.reset .emit) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program l)
 | .emit l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt emitCode Label.emit (.reset .hand) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
 | .hand l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand (.reset .done) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .reset s=>.load (fun _=>default) (.goto (fun _=>entry s))
 | .done=>.load (fun _=>default) .halt

def state (raw reader counter copied discard block body tally count markers header out : Bits) : Slot→Bits
 | .raw=>raw | .reader=>reader | .counter=>counter | .copyCounter=>copied
 | .discard=>discard | .block=>block | .body=>body | .tally=>tally
 | .count=>count | .countMarkers=>markers | .header=>header | .hand .input=>out | _=>[]
def initial (a b c : ℕ) : Config := TM2.init rawSlot (input a b c).reverse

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

theorem start_call (bits : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init rawSlot bits.reverse)
  ⟨some (entry (.read 0)),default,state [] bits [] [] [] [] [] [] [] [] [] []⟩
  (20*(1+bits.length)^2+1) := by
 have hi : (TM2.init rawSlot bits.reverse : Config)=
  ⟨some (.start 0),default,state bits.reverse [] [] [] [] [] [] [] [] [] [] []⟩ := by
  unfold TM2.init;congr 1;funext k;cases k with
   | hand j=>cases j <;> simp [state,rawSlot]
   | _=>simp [state,rawSlot]
 rw [hi]
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hr hc
 have e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.start 0),default,state bits.reverse [] [] [] [] [] [] [] [] [] [] []⟩
  ⟨some (.reset (.read 0)),default,state [] bits [] [] [] [] [] [] [] [] [] []⟩
  (20*(1+bits.length)^2) := by
  refine lift startCode startCode_injective Label.start (.reset (.read 0)) getIO putIO
   (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
   default _ _ _ _ _ _ _ ⟨bits.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k;fin_cases k <;> rfl
  · intro k;fin_cases k <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 1 rfl).elim | (rename_i k;cases k <;> rfl)
 exact e.trans (reset_call _ _ _)

def readFee (n : ℕ) (tail discard : Bits) := 500*(1+(natBits n++tail).length+discard.length)^2+1
theorem read_call (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.read i)),default,state [] (natBits n++tail) [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (.copy i)),default,state [] tail n.bits [] ((natBits n).reverse++discard) [] body tally [] [] [] []⟩
  (readFee n tail discard) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail discard (getRead default)
 have e := lift readCode readCode_injective (Label.read i) (.reset (.copy i)) getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _=>rfl)
  default
  (state [] (natBits n++tail) [] [] discard [] body tally [] [] [] [])
  (state [] tail n.bits [] ((natBits n).reverse++discard) [] body tally [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj .reader rfl).elim | exact (hj .value rfl).elim | exact (hj .output rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def copyFee (n : ℕ) := PaidWordCopy.budget n.bits.reverse+1
theorem copy_call (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.copy i)),default,state [] tail n.bits [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (.seed i false)),default,state [] tail n.bits n.bits discard [] body tally [] [] [] []⟩
  (copyFee n) := by
 have e0:=PaidWordCopy.source_exec n.bits.reverse
 simp only [PaidWordCopy.initial,PaidWordCopy.finalState,List.reverse_reverse] at e0
 have e:=lift copyCode copyCode_injective (Label.copy i) (.reset (.seed i false)) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default
  (state [] tail n.bits [] discard [] body tally [] [] [] [])
  (state [] tail n.bits n.bits discard [] body tally [] [] [] [])
  _ _ _ _ _ e0
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj .source rfl).elim | exact (hj .output rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def seedFee (i : Fin 3) (t : Bool) := 1+(block i t).length*((block i t).length+2)
theorem seed_call (i : Fin 3) (t : Bool) (tail counter copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.seed i t)),default,state [] tail counter copied discard [] body tally [] [] [] []⟩
  ⟨some (.repeat i t (.counter .borrow)),default,state [] tail counter copied discard (block i t) body tally [] [] [] []⟩
  (seedFee i t) := by
 refine ⟨1,?_,?_⟩
 · simp only [entry,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux,List.reverse_reverse]
   congr 2;funext k;cases k with
    | hand j=>cases j <;> simp [state]
    | _=>simp [state]
 · simp [entry,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,seedFee]

def repeatFee (n : ℕ) (bits out : Bits) :=
 20*(n+1)*(1+n.bits.length)^2+50*(n+1)*(1+bits.length+out.length+n*bits.length)^2+1

theorem repeat_body_call (i : Fin 3) (n : ℕ) (tail copied discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.repeat i false (.counter .borrow)),default,state [] tail n.bits copied discard (gateRecord i) body tally [] [] [] []⟩
  ⟨some (entry (.seed i true)),default,state [] tail [] copied discard []
    ((repeated n (gateRecord i)).reverse++body) tally [] [] [] []⟩
  (repeatFee n (gateRecord i) body) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.complete n n.bits (gateRecord i) body (getRepeat default) (binaryValue_bits n)
 have e:=lift (repeatCode false) (repeatCode_injective false) (Label.repeat i false)
  (.reset (.seed i true)) getRepeat putRepeat
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program (fun _=>rfl)
  default
  (state [] tail n.bits copied discard (gateRecord i) body tally [] [] [] [])
  (state [] tail [] copied discard [] ((repeated n (gateRecord i)).reverse++body) tally [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

private theorem repeat_false (n : ℕ) : repeated n [false]=List.replicate n false := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [repeated,List.replicate_succ] at ih ⊢

theorem repeat_tally_call (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (.repeat i true (.counter .borrow)),default,state [] tail [] n.bits discard [false] body tally [] [] [] []⟩
  ⟨some (entry (nextRead i)),default,state [] tail [] [] discard [] body
    (List.replicate n false++tally) [] [] [] []⟩
  (repeatFee n [false] tally) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.complete n n.bits [false] tally (getRepeat default) (binaryValue_bits n)
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun _ _ _=some ⟨none,_,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] [] ((repeated n [false]).reverse++tally)⟩ at hr
 rw [repeat_false,List.reverse_replicate] at hr
 have e:=lift (repeatCode true) (repeatCode_injective true) (Label.repeat i true)
  (.reset (nextRead i)) getRepeat putRepeat
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat.program (fun _=>rfl)
  default
  (state [] tail [] n.bits discard [false] body tally [] [] [] [])
  (state [] tail [] [] discard [] body (List.replicate n false++tally) [] [] [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def phaseFee (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :=
 readFee n tail discard+copyFee n+seedFee i false+repeatFee n (gateRecord i) body+
 seedFee i true+repeatFee n [false] tally

theorem phase_exec (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry (.read i)),default,state [] (natBits n++tail) [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry (nextRead i)),default,state [] tail [] [] ((natBits n).reverse++discard) []
   ((repeated n (gateRecord i)).reverse++body) (List.replicate n false++tally) [] [] [] []⟩
  (phaseFee i n tail discard body tally) := by
 exact ((((read_call i n tail discard body tally).trans
  (copy_call i n tail ((natBits n).reverse++discard) body tally)).trans
  (seed_call i false tail n.bits n.bits ((natBits n).reverse++discard) body tally)).trans
  (repeat_body_call i n tail n.bits ((natBits n).reverse++discard) body tally)).trans
  ((seed_call i true tail [] n.bits ((natBits n).reverse++discard)
   ((repeated n (gateRecord i)).reverse++body) tally).trans
   (repeat_tally_call i n tail ((natBits n).reverse++discard)
    ((repeated n (gateRecord i)).reverse++body) tally)) |>.mono (by simp [phaseFee];omega)

def lengthFee (m : ℕ) := 100*(m+1)*(1+2*m)^2+1
theorem length_call (discard body tally : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .length),default,state [] [] [] [] discard [] body tally [] [] [] []⟩
  ⟨some (entry .emit),default,state [] [] [] [] discard [] body [] tally.length.bits
    (List.replicate tally.length true) [] []⟩ (lengthFee tally.length) := by
 obtain ⟨ticks,hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 tally [] (getIO default)
 simp only [Nat.zero_add,List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e:=lift lengthCode lengthCode_injective Label.length (.reset .emit) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program (fun _=>rfl)
  default
  (state [] [] [] [] discard [] body tally [] [] [] [])
  (state [] [] [] [] discard [] body [] tally.length.bits (List.replicate tally.length true) [] [])
  _ _ _ _ _ ⟨ticks,hr,hc⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim | exact (hj 3 rfl).elim | (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def emitFee (m : ℕ) := 100*(1+m.bits.length)^2+1
theorem emit_call (m : ℕ) (discard body : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .emit),default,state [] [] [] [] discard [] body [] m.bits (List.replicate m true) [] []⟩
  ⟨some (entry .hand),default,state [] [] [] [] discard [] body [] m.bits
    (List.replicate m true) (natBits m).reverse []⟩ (emitFee m) := by
 obtain ⟨hr,hc⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete m [] (getIO default)
 simp only [List.append_nil,List.length_nil] at hr hc
 have e:=lift emitCode emitCode_injective Label.emit (.reset .hand) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _=>rfl)
  default
  (state [] [] [] [] discard [] body [] m.bits (List.replicate m true) [] [])
  (state [] [] [] [] discard [] body [] m.bits (List.replicate m true) (natBits m).reverse [])
  _ _ _ _ (100*(1+m.bits.length)^2)
  ⟨4*m.bits.length+5,hr,hc.le.trans (by nlinarith)⟩
  (by intro k;fin_cases k <;> rfl) (by intro k;fin_cases k <;> rfl)
  (by intro j hj;cases j <;> first | rfl | exact (hj 0 rfl).elim | exact (hj 2 rfl).elim |
      (rename_i k;cases k <;> rfl))
 exact e.trans (reset_call _ _ _)

def handFee (header body : Bits) := PaidFractionMultiplicationAdditionHandoff.handoffBudget header body+1
theorem hand_call (discard body count markers header : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
  ⟨some (entry .hand),default,state [] [] [] [] discard [] body [] count markers header []⟩
  ⟨some (entry .done),default,state [] [] [] [] discard [] [] [] count markers [] (body++header)⟩
  (handFee header body) := by
 have e:=lift handCode handCode_injective Label.hand (.reset .done) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  default
  (state [] [] [] [] discard [] body [] count markers header [])
  (state [] [] [] [] discard [] [] [] count markers [] (body++header))
  _ _ _ _ _ (PaidFractionMultiplicationAdditionHandoff.source_exec header body)
  (by intro k;cases k <;> rfl) (by intro k;cases k <;> rfl)
  (by intro j hj;cases j with
    | hand k=>cases k <;> first | rfl | exact (hj .input rfl).elim
    | _=>first | rfl | exact (hj .first rfl).elim | exact (hj .second rfl).elim)
 exact e.trans (reset_call _ _ _)

def gateCount (a b c : ℕ) : ℕ := a+b+c
def discardWord (a b c : ℕ) : Bits := (input a b c).reverse
def finalState (a b c : ℕ) : Slot→Bits := state [] [] [] [] (discardWord a b c) [] [] []
 (gateCount a b c).bits (List.replicate (gateCount a b c) true) [] (output a b c).reverse

def budget (a b c : ℕ) : ℕ :=
 20*(1+(input a b c).length)^2+1+
 phaseFee 0 a (natBits b++natBits c) [] [] []+
 phaseFee 1 b (natBits c) (natBits a).reverse (repeated a (gateRecord 0)).reverse (List.replicate a false)+
 phaseFee 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord 1)).reverse++(repeated a (gateRecord 0)).reverse)
  (List.replicate b false++List.replicate a false)+
 lengthFee (gateCount a b c)+emitFee (gateCount a b c)+
 handFee (natBits (gateCount a b c)).reverse (body a b c).reverse+1

theorem source_exec (a b c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b c) ⟨none,default,finalState a b c⟩ (budget a b c) := by
 have e0:=start_call (input a b c)
 have e1:=phase_exec 0 a (natBits b++natBits c) [] [] []
 have e2:=phase_exec 1 b (natBits c) (natBits a).reverse
  (repeated a (gateRecord 0)).reverse (List.replicate a false)
 have e3:=phase_exec 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord 1)).reverse++(repeated a (gateRecord 0)).reverse)
  (List.replicate b false++List.replicate a false)
 simp only [List.append_nil] at e1 e2 e3
 -- The tally order is immaterial because every tally bit is false.
 have ht : List.replicate c false++(List.replicate b false++List.replicate a false)=
  List.replicate (gateCount a b c) false := by
  rw [←List.replicate_add,←List.replicate_add]
  congr 1;unfold gateCount;omega
 have hb : (repeated c (gateRecord 2)).reverse++
  ((repeated b (gateRecord 1)).reverse++(repeated a (gateRecord 0)).reverse)=(body a b c).reverse := by
  simp only [body,List.reverse_append,List.append_assoc]
 have hd : (natBits c).reverse++((natBits b).reverse++(natBits a).reverse)=discardWord a b c := by
  simp only [discardWord,input,List.reverse_append,List.append_assoc]
 rw [ht,hb,hd] at e3
 have ep:=((e0.trans e1).trans e2).trans e3
 have e4:=length_call (discardWord a b c) (body a b c).reverse (List.replicate (gateCount a b c) false)
 simp only [List.length_replicate] at e4
 have e5:=emit_call (gateCount a b c) (discardWord a b c) (body a b c).reverse
 have e6:=hand_call (discardWord a b c) (body a b c).reverse (gateCount a b c).bits
  (List.replicate (gateCount a b c) true) (natBits (gateCount a b c)).reverse
 have hf : (body a b c).reverse++(natBits (gateCount a b c)).reverse=(output a b c).reverse := by
  simp only [output,gateCount,List.reverse_append]
 rw [hf] at e6
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (entry .done),default,finalState a b c⟩
  ⟨none,default,finalState a b c⟩ 1 := ⟨1,rfl,le_rfl⟩
 exact (((ep.trans e4).trans e5).trans e6).trans ed

theorem output_state (a b c : ℕ) : finalState a b c outputSlot=(output a b c).reverse := rfl

def sizeBudget (a b c : ℕ) := PaidResidualCompiler.rawBudget (K:=Slot) (input a b c) (output a b c) (budget a b c)
theorem raw_word :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
  ∀ a b c, Runs M (input a b c) (FiniteAlgorithmContract.wordBits (word a b c))
   (coef*sizeBudget a b c) (coef*sizeBudget a b c) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨states,coef,M,hcoef,?_⟩
 intro a b c
 rw [←output_eq_wordBits]
 exact hM _ _ _ default _ (source_exec a b c) (output_state a b c)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05Word

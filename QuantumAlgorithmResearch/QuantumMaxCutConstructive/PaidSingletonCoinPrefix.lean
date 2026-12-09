import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Paid extraction of the actual fixed-length singleton block from the real
prefix, invocation of the fixed raw child, and preservation of the suffix.
The count, fair bits and suffix all come from the one original input tape. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinPrefix

inductive Bank where | raw | reader | markers | payload | counter | temp | block | result | tail | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | start (l : Fin 1) | read (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Label) | readReset | counterTransfer (l : Fin 1)
 | take (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Label) | takeReset | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
 | tailTransfer (l : Fin 1) | finish (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SingletonCoinPrefixData.input
abbrev output := SingletonCoinPrefixData.output
def bit (a : ℕ) (bits : Reg a) := (FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getRead (v : Local) := v.1
def putRead (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.Local) : Local := (w,v.2)
def getTake (v : Local) := v.2.1
def putTake (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.Local) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getIO (v : Local) := v.2.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,v.2.2.1,w)
def startCode : Fin 2→Slot | 0=>.bank .raw | _=>.bank .reader
def readCode : Fin 3→Slot | 0=>.bank .reader | 1=>.bank .markers | _=>.bank .payload
def counterCode : Fin 2→Slot | 0=>.bank .payload | _=>.bank .counter
def takeCode : Fin 4→Slot
 | 0=>.bank .counter | 1=>.bank .temp | 2=>.bank .reader | _=>.bank .block
def rawCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank .block | .output=>.bank .result | k=>.unary k
def tailCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .tail
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank .result | .second=>.bank .tail | .input=>.bank .output | k=>.handoff k

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) :
 Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .start l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read .unary) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .read l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt readCode Label.read .readReset getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program l)
 | .readReset=>.load (fun _=>default) (.goto (fun _=>.counterTransfer 0))
 | .counterTransfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt counterCode Label.counterTransfer (.take (.counter .borrow)) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .take l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt takeCode Label.take .takeReset getTake putTake (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.program l)
 | .takeReset=>.load (fun _=>default) (.goto (fun _=>.call default))
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt rawCode Label.call (.tailTransfer 0) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .tailTransfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt tailCode Label.tailTransfer (.finish default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .finish l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.finish .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def initial {q : ℕ} (a : ℕ) (bits : Reg a) (tail : Bits) : Config q := TM2.init rawSlot (input a bits tail).reverse
def finalState (a : ℕ) (bits : Reg a) (tail : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output a bits tail).reverse
def budget (a : ℕ) (bits : Reg a) (tail : Bits) (time : ℕ) :=
 20*(1+(input a bits tail).length)^2+50*(1+(input a bits tail).length)^2+1+
 20*(1+a.bits.length)^2+
 150*(a+1)*(1+a.bits.length+(List.ofFn bits++tail).length+a)^2+1+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (List.ofFn bits).length time+20*(1+tail.length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget [bit a bits] tail.reverse+1

def transferred (T : Store) (src dst : Bank) :=
 Function.update (Function.update T src []) dst (T src).reverse
def called (T : Store) (word : Bits) := Function.update (Function.update T .block []) .result word.reverse
def handed (T : Store) (word : Bits) :=
 Function.update (Function.update (Function.update T .result []) .tail []) .output word.reverse

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {q : ℕ}
variable (M : TM0.Machine Symbol (Fin (q+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label q) (ret : Label q)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (P : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp P (program M) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [startCode]
private theorem readCode_inj : Function.Injective readCode := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [readCode]
private theorem counterCode_inj : Function.Injective counterCode := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [counterCode]
private theorem takeCode_inj : Function.Injective takeCode := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [takeCode]
private theorem rawCode_inj : Function.Injective rawCode := by intro a b h;cases a <;> cases b <;> simp_all [rawCode]
private theorem tailCode_inj : Function.Injective tailCode := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [tailCode]
private theorem handoffCode_inj : Function.Injective handoffCode := by intro a b h;cases a <;> cases b <;> simp_all [handoffCode]

private theorem transfer_call (code : Fin 2→Slot) (hinj : Function.Injective code)
 (src dst : Bank) (hne:src≠dst) (h0:code 0=.bank src) (h1:code 1=.bank dst)
 (labels : Fin 1→Label q) (ret : Label q)
 (hcode:∀ l,program M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
 (T : Store) (word : Bits) (hs:T src=word) (he:T dst=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels 0),default,state T⟩
  ⟨some ret,default,state (transferred T src dst)⟩ (20*(1+word.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 refine lift M code hinj labels ret getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram hcode default _ _ _ _ 0 none _
  ⟨word.length+1,hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [h0,h1,state,hs,he]
 · intro k;fin_cases k <;> simp [h0,h1,state,transferred,hs,hne]
 · intro j hj;cases j with
   | bank b=>
    have hf:b≠src:=by intro h;apply hj 0;rw [h0,h]
    have ht:b≠dst:=by intro h;apply hj 1;rw [h1,h]
    simp [state,transferred,hf,ht]
   | _=>rfl

def startStore (a : ℕ) (bits : Reg a) (tail : Bits) : Store :=
 Function.update (fun _=>[]) .raw (input a bits tail).reverse
private theorem start_call (a : ℕ) (bits : Reg a) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial a bits tail)
  ⟨some (.read .unary),default,state (transferred (startStore a bits tail) .raw .reader)⟩
  (20*(1+(input a bits tail).length)^2) := by
 have hi:initial (q:=q) a bits tail=⟨some (.start 0),default,state (startStore a bits tail)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,startStore,rawSlot,Function.update_apply]
 rw [hi]
 have e:=transfer_call M startCode startCode_inj .raw .reader (by decide) rfl rfl Label.start (.read .unary)
  (fun _=>rfl) (startStore a bits tail) (input a bits tail).reverse rfl rfl
 simpa only [List.length_reverse] using e

def readResult (T : Store) (a : ℕ) (suffix : Bits) :=
 Function.update (Function.update T .reader suffix) .payload a.bits.reverse
private theorem read_call (T : Store) (a : ℕ) (suffix : Bits)
 (hr:T .reader=natBits a++suffix) (hm:T .markers=[]) (hp:T .payload=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read .unary),default,state T⟩
  ⟨some .readReset,putRead default (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField a.bits none),state (readResult T a suffix)⟩
  (50*(1+(natBits a++suffix).length)^2) := by
 obtain ⟨ticks,hrun,hclock⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.valid_execution a suffix [] (getRead default)
 refine lift M readCode readCode_inj Label.read .readReset getRead putRead
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.program (fun _=>rfl)
  default _ _ _ _ .unary (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField a.bits none) _
  ⟨ticks,hrun,hclock⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [state,readCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,hr,hm,hp]
 · intro k;fin_cases k <;> simp [state,readCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,readResult,hm]
 · intro j hj;cases j with
   | bank b=>
    have hr:b≠.reader:=by intro h;apply hj 0;subst b;rfl
    have hp:b≠.payload:=by intro h;apply hj 2;subst b;rfl
    simp [state,readResult,hr,hp]
   | _=>rfl

private theorem reset_call (labels : Label q) (next : Label q) (v : Local) (T : Store)
 (hcode:program M labels=.load (fun _=>default) (.goto (fun _=>next))) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some labels,v,state T⟩ ⟨some next,default,state T⟩ 1 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,hcode,TM2.stepAux]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,hcode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

def taken (T : Store) (tail block : Bits) :=
 Function.update (Function.update (Function.update T .counter []) .reader tail) .block block.reverse
private theorem take_call (T : Store) (bits tail : Bits) (a : ℕ)
 (hbits:bits.length=a) (hc:T .counter=a.bits) (ht:T .temp=[])
 (hr:T .reader=bits++tail) (hb:T .block=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.take (.counter .borrow)),default,state T⟩
  ⟨some .takeReset,putTake default ((false,none),none),state (taken T tail bits)⟩
  (150*(a+1)*(1+a.bits.length+(bits++tail).length+a)^2) := by
 obtain ⟨ticks,hrun,hclock⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.complete_prefix bits tail [] a.bits (getTake default) (by rw [binaryValue_bits,hbits])
 refine lift M takeCode takeCode_inj Label.take .takeReset getTake putTake
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CountedTake.program (fun _=>rfl)
  default _ _ _ _ (.counter .borrow) ((false,none),none) _
  ⟨ticks,hrun,?_⟩ ?_ ?_ ?_
 · simpa only [List.length_nil,Nat.add_zero,hbits] using hclock
 · intro k;fin_cases k <;> simp [state,takeCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad,hc,ht,hr,hb]
 · intro k;fin_cases k <;> simp [state,takeCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad,taken,ht]
 · intro j hj;cases j with
   | bank b=>
    have hc:b≠.counter:=by intro h;apply hj 0;subst b;rfl
    have hr:b≠.reader:=by intro h;apply hj 2;subst b;rfl
    have hb:b≠.block:=by intro h;apply hj 3;subst b;rfl
    simp [state,taken,hc,hr,hb]
   | _=>rfl

private theorem raw_call (T : Store) (word out : Bits) (time space : ℕ)
 (hs:T .block=word.reverse) (ho:T .result=[]) (h:Runs M word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state T⟩
  ⟨some (.tailTransfer 0),default,state (called T out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift M rawCode rawCode_inj Label.call (.tailTransfer 0) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,ho]
 · intro k;cases k <;> simp [state,rawCode,called,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro j hj;cases j with
   | bank b=>
    have hs:b≠.block:=by intro h;apply hj .raw;subst b;rfl
    have ho:b≠.result:=by intro h;apply hj .output;subst b;rfl
    simp [state,called,hs,ho]
   | unary k=>cases k with
     | raw=>rfl
     | output=>rfl
     | reader=>exact (hj .reader rfl).elim
     | temp=>exact (hj .temp rfl).elim
     | left=>exact (hj .left rfl).elim
     | right=>exact (hj .right rfl).elim
   | _=>rfl

private theorem handoff_call (T : Store) (left right : Bits)
 (hl:T .result=left.reverse) (hr:T .tail=right.reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.finish default),default,state T⟩
  ⟨some .done,default,state (handed T (left++right))⟩
  (PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse) := by
 refine lift M handoffCode handoffCode_inj Label.finish .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases k <;> simp [state,handoffCode,handed,PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro j hj;cases j with
   | bank b=>
    have hl:b≠.result:=by intro h;apply hj .first;subst b;rfl
    have hr:b≠.tail:=by intro h;apply hj .second;subst b;rfl
    have ho:b≠.output:=by intro h;apply hj .input;subst b;rfl
    simp [state,handed,hl,hr,ho]
   | handoff k=>cases k <;> first | exact (hj .tempFirst rfl).elim | exact (hj .tempSecond rfl).elim | rfl
   | _=>rfl

/-- A fixed child consumes the physically extracted block. Its time and
space are explicit premises; the untouched suffix is physically transferred
and joined to the actual one-bit output. -/
theorem source_exec (a : ℕ) (bits : Reg a) (tail : Bits) (time space : ℕ)
 (hD:Runs M (List.ofFn bits) [bit a bits] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial a bits tail) ⟨none,default,finalState a bits tail⟩
  (budget a bits tail time) := by
 let T0:=startStore a bits tail
 let T1:=transferred T0 .raw .reader
 let T2:=readResult T1 a (List.ofFn bits++tail)
 let T3:=transferred T2 .payload .counter
 let T4:=taken T3 tail (List.ofFn bits)
 let T5:=called T4 [bit a bits]
 let T6:=transferred T5 .reader .tail
 let T7:=handed T6 (output a bits tail)
 have e0:=start_call M a bits tail
 have hr1:T1 .reader=natBits a++(List.ofFn bits++tail):=by
  simp [T1,transferred,T0,startStore,SingletonCoinPrefixData.input]
 have e1:=read_call M T1 a (List.ofFn bits++tail) hr1 rfl rfl
 have e2:=reset_call M .readReset (.counterTransfer 0) (putRead default (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField a.bits none)) T2 rfl
 have e3:=transfer_call M counterCode counterCode_inj .payload .counter (by decide) rfl rfl
  Label.counterTransfer (.take (.counter .borrow)) (fun _=>rfl) T2 a.bits.reverse rfl rfl
 have hc3:T3 .counter=a.bits:=by simp [T3,transferred,T2,readResult]
 have e4:=take_call M T3 (List.ofFn bits) tail a (by simp) hc3 rfl rfl rfl
 have e5:=reset_call M .takeReset (.call default) (putTake default ((false,none),none)) T4 rfl
 have e6:=raw_call M T4 (List.ofFn bits) [bit a bits] time space rfl rfl hD
 have e7:=transfer_call M tailCode tailCode_inj .reader .tail (by decide) rfl rfl
  Label.tailTransfer (.finish default) (fun _=>rfl) T5 tail rfl rfl
 have e8:=handoff_call M T6 [bit a bits] tail rfl rfl rfl
 have hout:output a bits tail=[bit a bits]++tail:=rfl
 rw [←hout] at e8
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state T7⟩ ⟨none,default,state T7⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans ed
 have hf:state T7=finalState a bits tail:=by
  funext k
  cases k with
  | bank b=>cases b <;> rfl
  | unary k=>cases k <;> rfl
  | handoff k=>cases k <;> rfl
 rw [hf] at ee
 apply ee.mono
 unfold budget
 simp only [input,SingletonCoinPrefixData.input,List.reverse_singleton,List.length_reverse,List.length_ofFn]
 omega

theorem output_only (a : ℕ) (bits : Reg a) (tail : Bits) :
 finalState a bits tail outputSlot=(output a bits tail).reverse:=by simp [finalState]

theorem outside (a : ℕ) (bits : Reg a) (tail : Bits) (k : Slot) (h:k≠outputSlot) :
 finalState a bits tail k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinPrefix

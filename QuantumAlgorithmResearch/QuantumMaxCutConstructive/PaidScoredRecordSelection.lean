import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual strict selection of two scored records.
The comparison receives real copied score words. Its returned bit is popped
and branched on; the chosen original payload and score are physically framed.
A tie retains the first record. Unselected banks remain for paid raw cleanup.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordSelection
inductive Slot where
 | record (side : Bool) (k : PaidScoredRecordInput.Slot)
 | copy (side : Bool) (k : PaidWordCopy.Slot)
 | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (side : Bool) (k : PaidFramedPairPack.Slot)
 | output
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | record (side : Bool) (l : PaidScoredRecordInput.Label)
 | bridge (l : Fin 1)
 | copy (side : Bool) (l : PaidWordCopy.Label)
 | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
 | choose | pack (side : Bool) (l : PaidFramedPairPack.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.record false default⟩
abbrev Local := PaidScoredRecordInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev rawSlot : Slot := .record false PaidScoredRecordInput.rawSlot
abbrev outputSlot : Slot := .output

def bridgeCode : Fin 2→Slot | 0=>.record false PaidScoredRecordInput.readerSlot | _=>.record true PaidScoredRecordInput.rawSlot
def copyCode (side : Bool) : PaidWordCopy.Slot→Slot
 | .source=>.record side PaidScoredRecordInput.scoreSlot | k=>.copy side k
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.copy true PaidWordCopy.outputSlot | .second=>.copy false PaidWordCopy.outputSlot
 | .input=>.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot | k=>.handoff k
def packCode (side : Bool) : PaidFramedPairPack.Slot→Slot
 | .left=>.record side PaidScoredRecordInput.payloadSlot
 | .right=>.record side PaidScoredRecordInput.scoreSlot
 | .output=>.output | k=>.pack side k

theorem bridgeCode_injective : Function.Injective bridgeCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]
theorem copyCode_injective (s : Bool) : Function.Injective (copyCode s) := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode]
theorem handoffCode_injective : Function.Injective handoffCode := by
 intro a b h;cases a <;> cases b <;> simp_all [handoffCode]
theorem packCode_injective (s : Bool) : Function.Injective (packCode s) := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode,PaidScoredRecordInput.payloadSlot,PaidScoredRecordInput.scoreSlot]

def getR (v : Local) := v.1
def putR (v : Local) (w : PaidScoredRecordInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def afterRecord {q : ℕ} (s : Bool) : Label q := if s then .copy false default else .bridge 0
def afterCopy {q : ℕ} (s : Bool) : Label q := if s then .handoff default else .copy true default

def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) : Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .record s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.record s) (Label.record s) (afterRecord s) getR putR (PaidScoredRecordInput.program l)
 | .bridge l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.record true default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .copy s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode s) (Label.copy s) (afterCopy s) getIO putIO (PaidWordCopy.program l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff (.call default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.call Label.call .choose getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .choose=>.pop (.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot) putIO
    (.branch (fun v=>(getIO v).getD false)
      (.load (fun v=>putIO v default) (.goto (fun _=>.pack true default)))
      (.load (fun v=>putIO v default) (.goto (fun _=>.pack false default))))
 | .pack s l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode s) (Label.pack s) .done getIO putIO (PaidFramedPairPack.program l)
 | .done=>.load (fun _=>default) .halt

structure Store where
 raw : Bool→Bits
 reader : Bool→Bits
 payload : Bool→Bits
 score : Bool→Bits
 copied : Bool→Bits
 callRaw : Bits
 flag : Bits
 output : Bits

def empty : Store := ⟨fun _=>[],fun _=>[],fun _=>[],fun _=>[],fun _=>[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .record s k=>PaidScoredRecordInput.state (X.raw s) (X.reader s) (X.payload s) [] (X.score s) k
 | .copy s k=>PaidWordCopy.state [] [] (X.copied s) k
 | .call k=>Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state X.callRaw [] [] [] [] X.flag k
 | .output=>X.output | _=>[]
def record (w : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := framed w++RedundantGridTable.encode x
def input (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := record u x++record v y
def initial {q : ℕ} (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config q := TM2.init rawSlot (input u v x y).reverse

def readStore (X : Store) (s : Bool) (w : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits) : Store :=
 {X with raw:=Function.update X.raw s [],reader:=Function.update X.reader s tail, payload:=Function.update X.payload s w.reverse,score:=Function.update X.score s (RedundantGridTable.encode x).reverse}
def selected (b : Bool) (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
 if b then record v y else record u x

def budget (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (time : ℕ) : ℕ :=
 PaidScoredRecordInput.budget u x (record v y)+20*(1+(record v y).length)^2+
 PaidScoredRecordInput.budget v y []+PaidWordCopy.budget (RedundantGridTable.encode x)+
 PaidWordCopy.budget (RedundantGridTable.encode y)+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode y).reverse (RedundantGridTable.encode x).reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode y++RedundantGridTable.encode x).length time+10+
 PaidFramedPairPack.budget (if decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x) then v else u)
  (RedundantGridTable.encode (if decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x) then y else x))+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (t : K→Bits) (hi : ∀ k,T (code k)=t k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S t=T := by
 classical
 funext j
 by_cases h : ∃ k,code k=j
 · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S t hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S t j (by simpa using h)]
   exact (ho j (by simpa using h)).symm

private theorem lift {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (labels : Λ→Label q) (ret : Label q) (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (P : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
 (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (B : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get default,s⟩ ⟨none,last,t⟩ B)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l),default,S⟩ ⟨some ret,put default last,T⟩ B := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
  hg hp P (program M) hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT ho
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

theorem record_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (s : Bool)
 (w : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (tail : Bits)
 (hr : X.raw s=(PaidScoredRecordInput.input w x tail).reverse)
 (he : X.reader s=[] ∧ X.payload s=[] ∧ X.score s=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.record s default),default,state X⟩
  ⟨some (afterRecord s),default,state (readStore X s w x tail)⟩ (PaidScoredRecordInput.budget w x tail) := by
 have e:=lift M (Slot.record s) (fun _ _ h=>(Slot.record.inj h).2) (Label.record s) (afterRecord s)
  getR putR (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidScoredRecordInput.program (fun _=>rfl) (state X) (state (readStore X s w x tail))
  (PaidScoredRecordInput.initial w x tail).stk (PaidScoredRecordInput.finalState w x tail)
  default default _ (PaidScoredRecordInput.source_exec w x tail)
  (by intro k;cases k with
      | frame k=>cases k <;> simp [state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,PaidScoredRecordInput.initial,PaidScoredRecordInput.rawSlot,TM2.init,he]
      | _=>simp [state,PaidScoredRecordInput.state,PaidScoredRecordInput.initial,PaidScoredRecordInput.rawSlot,TM2.init,hr,he])
  (by intro k;cases k with
      | frame k=>cases k <;> simp [state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,readStore,PaidScoredRecordInput.finalState,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store]
      | _=>simp [state,PaidScoredRecordInput.state,readStore,PaidScoredRecordInput.finalState,PaidScoredRecordInput.state])
  (by intro j hj;cases j with
      | record b k=>cases s <;> cases b <;> first | exact (hj k rfl).elim | rfl
      | _=>rfl)
 have hdefault : putR (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem bridge_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (tail : Bits)
 (hr : X.reader false=tail) (he : X.raw true=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.bridge 0),default,state X⟩
  ⟨some (.record true default),default,
   state {X with reader:=Function.update X.reader false [],raw:=Function.update X.raw true tail.reverse}⟩
  (20*(1+tail.length)^2) := by
 have er:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run tail [] (default : Symbol)
 have ec:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock tail [] (default : Symbol)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at er ec
 have e:=lift M bridgeCode bridgeCode_injective Label.bridge (.record true default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  (state X) (state {X with reader:=Function.update X.reader false [],raw:=Function.update X.raw true tail.reverse})
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair tail []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] tail.reverse) 0 default (20*(1+tail.length)^2)
  ⟨tail.length+1,er,ec.le.trans (by nlinarith)⟩
  (by intro i;fin_cases i <;> simp [bridgeCode,state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,hr,he,PaidScoredRecordInput.readerSlot,PaidScoredRecordInput.rawSlot])
  (by intro i;fin_cases i <;> simp [bridgeCode,state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,PaidScoredRecordInput.readerSlot,PaidScoredRecordInput.rawSlot])
  (by intro j hj;cases j with
      | record b k=>cases b <;> cases k with
        | frame k=>cases k <;> first | exact (hj 0 rfl).elim | rfl
        | raw=>first | exact (hj 1 rfl).elim | rfl
        | _=>rfl
      | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem copy_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (s : Bool) (word : Bits)
 (hs : X.score s=word.reverse) (he : X.copied s=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.copy s default),default,state X⟩
  ⟨some (afterCopy s),default,state {X with copied:=Function.update X.copied s word.reverse}⟩
  (PaidWordCopy.budget word) := by
 have e:=lift M (copyCode s) (copyCode_injective s) (Label.copy s) (afterCopy s) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state X) (state {X with copied:=Function.update X.copied s word.reverse})
  (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word) default default _ (PaidWordCopy.source_exec word)
  (by intro k;cases k <;> simp [copyCode,state,PaidScoredRecordInput.state,PaidWordCopy.state,PaidWordCopy.initial,PaidWordCopy.state,hs,he,PaidScoredRecordInput.scoreSlot])
  (by intro k;cases k <;> simp [copyCode,state,PaidScoredRecordInput.state,PaidWordCopy.state,PaidWordCopy.finalState,PaidWordCopy.state,hs,PaidScoredRecordInput.scoreSlot])
  (by intro j hj;cases j with
      | copy b k=>cases s <;> cases b <;> cases k <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem handoff_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (x y : Bits)
 (hx : X.copied false=x.reverse) (hy : X.copied true=y.reverse) (he : X.callRaw=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.handoff default),default,state X⟩
  ⟨some (.call default),default,state {X with copied:=fun _=>[],callRaw:=(y++x).reverse}⟩
  (PaidFractionMultiplicationAdditionHandoff.handoffBudget y.reverse x.reverse) := by
 have hlabel : (default : PaidFractionMultiplicationAdditionHandoff.Label) =
   .transfer .firstToTemp 0 := rfl
 have hget : getIO (default : Local) = (default : Symbol) := rfl
 have e:=lift M handoffCode handoffCode_injective Label.handoff (.call default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  (state X) (state {X with copied:=fun _=>[],callRaw:=(y++x).reverse})
  (PaidFractionMultiplicationAdditionHandoff.state y.reverse x.reverse [] [] [])
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (y++x).reverse) default default _
  (by simpa only [List.reverse_append,hlabel,hget] using PaidFractionMultiplicationAdditionHandoff.source_exec y.reverse x.reverse)
  (by intro k;cases k <;> simp [state,PaidWordCopy.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hx,hy,he,PaidWordCopy.outputSlot,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot])
  (by intro k;cases k <;> simp [state,PaidWordCopy.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,PaidWordCopy.outputSlot,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot])
  (by intro j hj;cases j with
      | copy b k=>cases b <;> cases k <;> first | exact (hj .first rfl).elim | exact (hj .second rfl).elim | rfl
      | call k=>cases k <;> first | exact (hj .input rfl).elim | rfl
      | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem compare_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (input : Bits) (b : Bool) (time space : ℕ)
 (hr : X.callRaw=input.reverse) (he : X.flag=[]) (h : Runs M input [b] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state X⟩
  ⟨some .choose,default,state {X with callRaw:=[],flag:=[b]}⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget input.length time) := by
 have e:=lift M Slot.call (fun _ _ h=>Slot.call.inj h) Label.call .choose getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  (state X) (state {X with callRaw:=[],flag:=[b]}) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=q) input).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot ([b]:Bits).reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M input [b] time space h)
  (by intro k;cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot,TM2.init,hr,he])
  (by intro k;cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j <;> first | exact (hj _ rfl).elim | rfl)
 have hdefault : putCall (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem state_update_flag (X : Store) (bits : Bits) :
 Function.update (state X) (.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot) bits=state {X with flag:=bits} := by
 funext j
 cases j with
 | call k=>cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 | _=>simp [state]

theorem choose_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (b : Bool) (hb : X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .choose,default,state X⟩
  ⟨some (.pack b default),default,state {X with flag:=[]}⟩ 10 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,TM2.step,TM2.stepAux,program,state,getIO,putIO,hb,state_update_flag,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state] <;> rfl
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,TM2.step,TM2.stepAux,program,state,getIO,putIO,hb,state_update_flag,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state]

theorem pack_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (X : Store) (s : Bool) (word score : Bits)
 (hw : X.payload s=word.reverse) (hs : X.score s=score.reverse) (he : X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack s default),default,state X⟩
  ⟨some .done,default,state {X with payload:=Function.update X.payload s [],score:=Function.update X.score s [], output:=(framed word++score).reverse}⟩ (PaidFramedPairPack.budget word score) := by
 have e:=lift M (packCode s) (packCode_injective s) (Label.pack s) .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
  (state X) (state {X with payload:=Function.update X.payload s [],score:=Function.update X.score s [],output:=(framed word++score).reverse})
  (PaidFramedPairPack.initial word score).stk (PaidFramedPairPack.finalState word score) default default _
  (PaidFramedPairPack.source_exec word score)
  (by intro k;cases k with
      | frame k=>cases k <;> simp [packCode,state,PaidFramedPairPack.initial,PaidFramedPairPack.state]
      | _=>simp [packCode,state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,
          PaidFramedPairPack.initial,PaidFramedPairPack.state,hw,hs,he,PaidScoredRecordInput.payloadSlot,PaidScoredRecordInput.scoreSlot])
  (by intro k;cases k <;> simp [packCode,state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot,PaidScoredRecordInput.payloadSlot,PaidScoredRecordInput.scoreSlot])
  (by intro j hj;cases j with
      | record b k=>cases s <;> cases b <;> cases k with
        | frame k=>cases k <;> first | exact (hj .left rfl).elim | rfl
        | score=>first | exact (hj .right rfl).elim | rfl
        | _=>rfl
      | output=>exact (hj .output rfl).elim
      | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

def prepared (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Store :=
 {empty with payload:=fun s=>if s then v.reverse else u.reverse, score:=fun s=>if s then (RedundantGridTable.encode y).reverse else (RedundantGridTable.encode x).reverse}
def finalStore (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Store :=
 let b:=decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)
 let X:=prepared u v x y
 {X with payload:=Function.update X.payload b [],score:=Function.update X.score b [], output:=(selected b u v x y).reverse}
def finalState (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits := state (finalStore u v x y)

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1))) (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (time space : ℕ) (h : Runs M (RedundantGridTable.encode y++RedundantGridTable.encode x)
  [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial u v x y) ⟨none,default,finalState u v x y⟩ (budget u v x y time) := by
 let X0 : Store:={empty with raw:=Function.update empty.raw false (input u v x y).reverse}
 let X1:=readStore X0 false u x (record v y)
 let X2 : Store:={X1 with reader:=Function.update X1.reader false [],raw:=Function.update X1.raw true (record v y).reverse}
 let X3:=readStore X2 true v y []
 let X4 : Store:={X3 with copied:=Function.update X3.copied false (RedundantGridTable.encode x).reverse}
 let X5 : Store:={X4 with copied:=Function.update X4.copied true (RedundantGridTable.encode y).reverse}
 let X6 : Store:={X5 with copied:=fun _=>[],callRaw:=(RedundantGridTable.encode y++RedundantGridTable.encode x).reverse}
 let b:=decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)
 let X7 : Store:={X6 with callRaw:=[],flag:=[b]}
 let X8 : Store:={X7 with flag:=[]}
 have e0:=record_call M X0 false u x (record v y)
  (by simp [X0,empty,input,record,PaidScoredRecordInput.input,List.append_assoc]) (by simp [X0,empty])
 have e1:=bridge_call M X1 (record v y) (by simp [X1,readStore]) (by simp [X1,X0,readStore,empty])
 have e2:=record_call M X2 true v y [] (by simp [X2,PaidScoredRecordInput.input,record])
  (by simp [X2,X1,X0,readStore,empty])
 have e3:=copy_call M X3 false (RedundantGridTable.encode x) (by simp [X3,X2,X1,readStore])
  (by simp [X3,X2,X1,X0,readStore,empty])
 have e4:=copy_call M X4 true (RedundantGridTable.encode y) (by simp [X4,X3,readStore])
  (by simp [X4,X3,X2,X1,X0,readStore,empty])
 have e5:=handoff_call M X5 (RedundantGridTable.encode x) (RedundantGridTable.encode y)
  (by simp [X5,X4]) (by simp [X5]) (by simp [X5,X4,X3,X2,X1,X0,readStore,empty])
 have e6:=compare_call M X6 _ b time space rfl (by simp [X6,X5,X4,X3,X2,X1,X0,readStore,empty]) h
 have e7:=choose_call M X7 b rfl
 have e8:=pack_call M X8 b (if b then v else u) (RedundantGridTable.encode (if b then y else x))
  (by cases b <;> simp [X8,X7,X6,X5,X4,X3,X2,X1,X0,readStore,empty])
  (by cases b <;> simp [X8,X7,X6,X5,X4,X3,X2,X1,X0,readStore,empty])
  (by simp [X8,X7,X6,X5,X4,X3,X2,X1,X0,readStore,empty])
 let T : Store:={X8 with payload:=Function.update X8.payload b [],score:=Function.update X8.score b [], output:=(framed (if b then v else u)++RedundantGridTable.encode (if b then y else x)).reverse}
 have hf : state T=finalState u v x y := by
  have hh : X8=prepared u v x y := by
   dsimp only [X8,X7,X6,X5,X4,X3,X2,X1,X0,readStore,empty,prepared]
   congr 1 <;> first | rfl | (funext s;cases s <;> rfl)
  rw [show T={X8 with payload:=Function.update X8.payload b [],score:=Function.update X8.score b [], output:=(framed (if b then v else u)++RedundantGridTable.encode (if b then y else x)).reverse} from rfl,hh]
  have hp : framed (if b then v else u)++RedundantGridTable.encode (if b then y else x)=selected b u v x y := by cases b <;> rfl
  rw [hp]
  rfl
 have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state T⟩ ⟨none,default,state T⟩ 1:=⟨1,rfl,le_rfl⟩
 have hi : (initial (q:=q) u v x y)=⟨some (.record false default),default,state X0⟩ := by
  change (⟨some (.record false default),default,Function.update (fun _=>[]) rawSlot (input u v x y).reverse⟩ : Config q)=_
  congr 1;funext k;cases k with
  | record s k=>cases s <;> cases k with
    | frame k=>cases k <;> simp [state,PaidScoredRecordInput.state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store,X0,empty,rawSlot,PaidScoredRecordInput.rawSlot]
    | _=>simp [state,PaidScoredRecordInput.state,X0,empty,rawSlot,PaidScoredRecordInput.rawSlot]
  | copy s k=>cases k <;> simp [state,PaidWordCopy.state,X0,empty,rawSlot,PaidScoredRecordInput.rawSlot]
  | call k=>cases k <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.state,X0,empty,rawSlot,PaidScoredRecordInput.rawSlot]
  | _=>rfl
 rw [hi,←hf]
 simpa only [putR,putIO,putCall,afterRecord,afterCopy,budget,T,selected] using
  ((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans done

theorem output (u v : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 finalState u v x y outputSlot=(selected (decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)) u v x y).reverse := rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordSelection

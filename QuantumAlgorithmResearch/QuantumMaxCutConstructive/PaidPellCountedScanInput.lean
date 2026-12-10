import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenCount
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Measure the pending tokens of an actual prepared State and physically
produce its outer iteration count and frame. This does not initialize State. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellCountedScanInput
abbrev F := PaidPellScanStateInput.Slot
abbrev C := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot
abbrev H := PaidFractionMultiplicationAdditionHandoff.Slot
inductive Slot where | raw | copy (k : PaidWordCopy.Slot) | front (k : F) | count (k : C)
 | pack (k : PaidFramedPairPack.Slot) | hand (k : H) | output
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | copy (l : PaidWordCopy.Label) | front (l : PaidPellScanStateInput.Label)
 | bridge (l : Fin 1) | count (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
 | drain (i : Fin 4) (l : Fin 1) | pack (l : PaidFramedPairPack.Label)
 | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.copy default⟩
abbrev Local := PaidPellScanStateInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellScanStateInput.Local) : Local := (w,v.2)
def getCount (v : Local) := v.2.1
def putCount (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.raw | .output=>.front PaidPellScanStateInput.rawSlot | j=>.copy j
def bridgeCode : Fin 2→Slot | 0=>.front PaidPellScanStateInput.readerSlot | _=>.count .raw
def drainKey : Fin 4→F
  | 0=>PaidPellScanStateInput.contextSlot
  | 1=>PaidPellScanStateInput.precisionSlot
  | 2=>PaidPellScanStateInput.incPayloadSlot
  | _=>PaidPellScanStateInput.incScoreSlot
def afterDrain {q : ℕ} (i : Fin 4) : Label q :=
 if h:i.val+1<4 then .drain ⟨i.val+1,h⟩ 0 else .pack default
def packCode : PaidFramedPairPack.Slot→Slot | .left=>.raw | j=>.pack j
def handCode : H→Slot
 | .first=>.count .output | .second=>.pack .output | .input=>.output | j=>.hand j
def program {q : ℕ} (R : TM0.Machine Symbol (Fin (q+1))) :
 Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.front default) getIO putIO (PaidWordCopy.program l)
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.bridge 0) getFront putFront (PaidPellScanStateInput.program l)
 | .bridge l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt bridgeCode Label.bridge (.count default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .count l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.count Label.count (.drain 0 0) getCount putCount (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R l)
 | .drain i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.front (drainKey i)) (Label.drain i) (afterDrain i)
    getIO putIO (Normalization.drainProgram l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.hand default) getIO putIO (PaidFramedPairPack.program l)
 | .hand l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def state (raw : Bits) (front : F→Bits) (countRaw countOut packed out : Bits) : Slot→Bits
 | .raw=>raw | .front j=>front j
 | .count j=>match j with | .raw=>countRaw | .output=>countOut | _=>[]
 | .pack j=>match j with | .output=>packed | _=>[]
 | .output=>out | .copy _=>[] | .hand _=>[]
def empty : F→Bits := fun _=>[]
abbrev input := PaidPellScanStateInput.input
def initial {q : ℕ} (word : Bits) : Config q := TM2.init rawSlot word.reverse
def outputWord (word count : Bits) : Bits := count++framed word
def finalState (word count : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (outputWord word count).reverse
def drainBudget (word : Bits) := word.length^2+3*word.length+3
def budget (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending count : Bits) (time : ℕ) :=
 let word:=input Aword k u x pending
 PaidWordCopy.budget word+PaidPellScanStateInput.budget Aword k u x pending+
 20*(1+pending.length)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget pending.length time+
 drainBudget Aword+drainBudget (natBits k)+drainBudget u+drainBudget (RedundantGridTable.encode x)+
 PaidFramedPairPack.budget word []+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget count.reverse (framed word).reverse+1

def sourceSize (C n : ℕ) : ℕ := 100000000*(1+n)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3)
def sizeBudget (C n : ℕ) : ℕ := (1+n)^2+sourceSize C n+(1+5*n+2)^2
private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
  classical
  funext j
  by_cases h:∃k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {q : ℕ} (R : TM0.Machine TM.Symbol (Fin (q+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label q) (ret : Label q) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀v w,get (put v w)=w) (hp : ∀v w z,put (put v w) z=put v z)
    (hs : ∀v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀l,program R (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,last,t⟩ B)
    (hS : ∀k,S (code k)=s k) (hT : ∀k,T (code k)=t k)
    (ho : ∀j,(∀k,code k≠j)→T j=S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some (labels l),default,S⟩ ⟨some ret,put default last,T⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M (program R) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf:=frame_eq code hinj S T t hT ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_inj : Function.Injective copyCode := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem bridgeCode_inj : Function.Injective bridgeCode := by
 intro a b h;fin_cases a <;> fin_cases b <;> simp_all [bridgeCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
private theorem handCode_inj : Function.Injective handCode := by
 intro a b h;cases a <;> cases b <;> simp_all [handCode]

theorem drain_call {q : ℕ} (R : TM0.Machine Symbol (Fin (q+1))) (i : Fin 4)
 (raw : Bits) (front : F→Bits) (count : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some (.drain i 0),default,state raw front [] count [] []⟩
 ⟨some (afterDrain i),default,state raw (Function.update front (drainKey i) []) [] count [] []⟩
 (drainBudget (front (drainKey i))) := by
 have hr:=Normalization.drain_run (front (drainKey i)) (default : Symbol)
 have hc:=Normalization.drain_clock (front (drainKey i)) (default : Symbol)
 refine lift R (fun _ : Fin 1=>.front (drainKey i)) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain i) (afterDrain i) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Normalization.drainProgram (fun _=>rfl) _ _ _ _ _ _ _ ⟨(front (drainKey i)).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;rfl
 · intro j;fin_cases j;simp [state]
 · intro j hj;cases j with
   | front j=>simp [state,Function.update_of_ne (fun h=>hj 0 (congrArg Slot.front h.symm))]
   | _=>rfl

private theorem clear_front (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
 Function.update (Function.update (Function.update (Function.update
 (Function.update (PaidPellScanStateInput.finalState Aword k u x pending)
 PaidPellScanStateInput.readerSlot []) (drainKey 0) []) (drainKey 1) []) (drainKey 2) []) (drainKey 3) []=empty := by
 funext j
 by_cases hc:j=PaidPellScanStateInput.contextSlot
 · subst j;simp [drainKey,empty,PaidPellScanStateInput.contextSlot,PaidPellScanStateInput.precisionSlot,
    PaidPellScanStateInput.incPayloadSlot,PaidPellScanStateInput.incScoreSlot,PaidPellScanStateInput.readerSlot]
 by_cases hk:j=PaidPellScanStateInput.precisionSlot
 · subst j;simp [drainKey,empty,PaidPellScanStateInput.precisionSlot,PaidPellScanStateInput.incPayloadSlot,
    PaidPellScanStateInput.incScoreSlot,PaidPellScanStateInput.readerSlot]
 by_cases hu:j=PaidPellScanStateInput.incPayloadSlot
 · subst j;simp [drainKey,empty,PaidPellScanStateInput.incPayloadSlot,PaidPellScanStateInput.incScoreSlot,PaidPellScanStateInput.readerSlot]
 by_cases hx:j=PaidPellScanStateInput.incScoreSlot
 · subst j;simp [drainKey,empty,PaidPellScanStateInput.incScoreSlot]
 by_cases hr:j=PaidPellScanStateInput.readerSlot
 · subst j;simp [drainKey,empty,PaidPellScanStateInput.contextSlot,PaidPellScanStateInput.precisionSlot,
    PaidPellScanStateInput.incPayloadSlot,PaidPellScanStateInput.incScoreSlot,PaidPellScanStateInput.readerSlot]
 simp only [drainKey,Function.update_of_ne hc,Function.update_of_ne hk,Function.update_of_ne hu,
  Function.update_of_ne hx,Function.update_of_ne hr,empty]
 exact PaidPellScanStateInput.outside Aword k u x pending j hc hk hu hx hr

theorem source_exec {q : ℕ} (R : TM0.Machine Symbol (Fin (q+1)))
 (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending count : Bits) (time space : ℕ)
 (h : Runs R pending count time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) (initial (input Aword k u x pending))
 ⟨none,default,finalState (input Aword k u x pending) count⟩ (budget Aword k u x pending count time) := by
 let word:=input Aword k u x pending
 let F0:=PaidPellScanStateInput.finalState Aword k u x pending
 let F1:=Function.update F0 PaidPellScanStateInput.readerSlot []
 let F2:=Function.update F1 (drainKey 0) []
 let F3:=Function.update F2 (drainKey 1) []
 let F4:=Function.update F3 (drainKey 2) []
 let F5:=Function.update F4 (drainKey 3) []
 let rawFront:=Function.update empty PaidPellScanStateInput.rawSlot word.reverse
 have e0:=lift R copyCode copyCode_inj Label.copy (.front default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state word.reverse empty [] [] [] []) (state word.reverse rawFront [] [] [] [])
  (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word) default default _ (PaidWordCopy.source_exec word)
  (by intro j;cases j <;> rfl)
  (by intro j;cases j <;> simp [copyCode,state,rawFront,PaidWordCopy.finalState,PaidWordCopy.state])
  (by intro j hj;cases j with
    | raw=>exact (hj .source rfl).elim
    | front j=>simp [state,rawFront,Function.update_of_ne (fun h=>hj .output (congrArg Slot.front h.symm))]
    | _=>rfl)
 have e1:=lift R Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.bridge 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanStateInput.program (fun _=>rfl)
  (state word.reverse rawFront [] [] [] []) (state word.reverse F0 [] [] [] [])
  (PaidPellScanStateInput.initial Aword k u x pending).stk F0 default default _
  (PaidPellScanStateInput.source_exec Aword k u x pending)
  (by intro j;rfl) (by intro j;rfl)
  (by intro j hj;cases j with | front j=>exact (hj j rfl).elim | _=>rfl)
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run pending [] (default : Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock pending [] (default : Symbol)
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
 have e2:=lift R bridgeCode bridgeCode_inj Label.bridge (.count default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  (state word.reverse F0 [] [] [] []) (state word.reverse F1 pending.reverse [] [] [])
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair pending []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] pending.reverse) 0 default (20*(1+pending.length)^2)
  ⟨pending.length+1,hr,hc.le.trans (by nlinarith)⟩
  (by intro j;fin_cases j <;> rfl)
  (by intro j;fin_cases j <;> simp [bridgeCode,state,F1])
  (by intro j hj;cases j with
    | front j=>simp [state,F1,Function.update_of_ne (fun h=>hj 0 (congrArg Slot.front h.symm))]
    | count j=>cases j <;> first | exact (hj 1 rfl).elim | rfl
    | _=>rfl)
 have e3:=lift R Slot.count (fun _ _ h=>Slot.count.inj h) Label.count (.drain 0 0) getCount putCount
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R) (fun _=>rfl)
  (state word.reverse F1 pending.reverse [] [] []) (state word.reverse F1 [] count.reverse [] [])
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=q) pending).stk (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot count.reverse)
  default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec R pending count time space h)
  (by intro j;cases j <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial,TM2.init,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot])
  (by intro j;cases j <;> simp [state,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j with | count j=>exact (hj j rfl).elim | _=>rfl)
 have d0:=drain_call R 0 word.reverse F1 count.reverse
 have d1:=drain_call R 1 word.reverse F2 count.reverse
 have d2:=drain_call R 2 word.reverse F3 count.reverse
 have d3:=drain_call R 3 word.reverse F4 count.reverse
 have hf:F5=empty:=clear_front Aword k u x pending
 dsimp only [F5] at hf
 rw [hf] at d3
 have e4:=lift R packCode packCode_inj Label.pack (.hand default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFramedPairPack.program (fun _=>rfl)
  (state word.reverse empty [] count.reverse [] []) (state [] empty [] count.reverse (framed word).reverse [])
  (PaidFramedPairPack.initial word []).stk (PaidFramedPairPack.finalState word []) default default _
  (PaidFramedPairPack.source_exec word [])
  (by intro j;cases j with | frame j=>cases j <;> rfl | _=>rfl)
  (by
    intro j
    cases j with
    | frame j=>cases j <;> simp [state,packCode,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
    | _=>simp [state,packCode,PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot])
  (by
    intro j hj
    cases j with
    | raw=>exact (hj .left rfl).elim
    | pack j=>cases j with
      | left=>rfl
      | right=>exact (hj .right rfl).elim
      | frame j=>exact (hj (.frame j) rfl).elim
      | output=>exact (hj .output rfl).elim
    | _=>rfl)
 have e5:=lift R handCode handCode_inj Label.hand .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  (state [] empty [] count.reverse (framed word).reverse [])
  (state [] empty [] [] [] (outputWord word count).reverse)
  (PaidFractionMultiplicationAdditionHandoff.state count.reverse (framed word).reverse [] [] [])
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] ((framed word).reverse++count.reverse))
  default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec count.reverse (framed word).reverse)
  (by intro j;cases j <;> rfl)
  (by intro j;cases j <;> simp [state,handCode,outputWord,List.reverse_append,PaidFractionMultiplicationAdditionHandoff.state])
  (by intro j hj;cases j with
    | count j=>cases j <;> first | exact (hj .first rfl).elim | rfl
    | pack j=>cases j <;> first | exact (hj .second rfl).elim | rfl
    | output=>exact (hj .input rfl).elim
    | _=>rfl)
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R) ⟨some .done,default,state [] empty [] [] [] (outputWord word count).reverse⟩
  ⟨none,default,state [] empty [] [] [] (outputWord word count).reverse⟩ 1:=⟨1,rfl,le_rfl⟩
 have hi:initial (q:=q) word=⟨some (.copy default),default,state word.reverse empty [] [] [] []⟩:=by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | front j=>simp [state,empty,rawSlot]
  | count j=>cases j <;> simp [state,rawSlot]
  | pack j=>cases j <;> simp [state,rawSlot]
  | _=>simp [state,rawSlot]
 have ho:state [] empty [] [] [] (outputWord word count).reverse=finalState word count:=by
  funext j
  cases j with
  | front j=>simp [state,empty,finalState,outputSlot]
  | count j=>cases j <;> simp [state,finalState,outputSlot]
  | pack j=>cases j <;> simp [state,finalState,outputSlot]
  | _=>simp [state,finalState,outputSlot]
 have ee:=((((((((((e0.trans e1).trans e2).trans e3).trans d0).trans d1).trans d2).trans d3).trans e4).trans e5).trans ed)
 rw [ho] at ee
 rw [hi]
 apply ee.mono
 have hd0:F1 (drainKey 0)=Aword.reverse:=rfl
 have hd1:F2 (drainKey 1)=(natBits k).reverse:=rfl
 have hd2:F3 (drainKey 2)=u.reverse:=rfl
 have hd3:F4 (drainKey 3)=(RedundantGridTable.encode x).reverse:=rfl
 rw [hd0,hd1,hd2,hd3]
 simp only [budget,drainBudget,List.length_reverse]
 exact le_rfl


theorem component_lengths (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
 let n:=(input Aword k u x pending).length
 Aword.length ≤ n ∧ (natBits k).length ≤ n ∧ u.length ≤ n ∧
 (RedundantGridTable.encode x).length ≤ n ∧ pending.length ≤ n := by
 simp only [input,PaidPellScanStateInput.input,PaidScoredRecordInput.input,framed,List.length_append]
 omega

theorem output_length (word count : Bits) (hc:count.length ≤ 2*word.length+1) :
 (outputWord word count).length ≤ 5*word.length+2 := by
 have hf:=PaidFramedPairPack.framed_length_bound word
 simp only [outputWord,List.length_append]
 omega

theorem budget_bound (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
 (pending count : Bits) (C : ℕ)
 (hc:count.length ≤ 2*(input Aword k u x pending).length+1) :
 let n:=(input Aword k u x pending).length
 budget Aword k u x pending count (C*(1+n)^3) ≤ sourceSize C n := by
 let word:=input Aword k u x pending
 let n:=word.length
 obtain ⟨ha,hk,hu,hx,hp⟩:=component_lengths Aword k u x pending
 change count.length ≤ 2*n+1 at hc
 have hcopy:=PaidWordCopy.budget_bound word
 change PaidWordCopy.budget word ≤ 100*(1+n)^2 at hcopy
 have hfront:PaidPellScanStateInput.budget Aword k u x pending=200000*(1+n)^3:=rfl
 have hbridge:20*(1+pending.length)^2 ≤ 20*(1+n)^2:=by gcongr
 have hcall:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget pending.length (C*(1+n)^3) ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3):=by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have hd (a : Bits) (h:a.length ≤ n) : drainBudget a ≤ 7*(1+n)^2 := by
  have h2:=Nat.pow_le_pow_left h 2
  unfold drainBudget
  nlinarith only [h,h2,Nat.zero_le n,Nat.zero_le (n^2)]
 have hda:=hd Aword ha
 have hdk:=hd (natBits k) hk
 have hdu:=hd u hu
 have hdx:=hd (RedundantGridTable.encode x) hx
 have hpack:PaidFramedPairPack.budget word []=100000*(1+n)^3:=rfl
 have hf:=PaidFramedPairPack.framed_length_bound word
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  count.reverse (framed word).reverse
  (L:=3*n+1) (by simpa only [List.length_reverse] using (show count.length ≤ 3*n+1 by omega))
  (by simpa only [List.length_reverse] using hf)
 have hh2:100*(1+(3*n+1))^2 ≤ 1600*(1+n)^2:=by nlinarith only [Nat.zero_le n,Nat.zero_le (n^2)]
 have h23:(1+n)^2 ≤ (1+n)^3:=Nat.pow_le_pow_right (by omega) (by decide)
 have h13:1 ≤ (1+n)^3:=Nat.one_le_pow 3 _ (by omega)
 change budget Aword k u x pending count (C*(1+n)^3) ≤ sourceSize C n
 unfold budget
 dsimp only
 rw [hfront,hpack]
 change PaidWordCopy.budget word+200000*(1+n)^3+20*(1+pending.length)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget pending.length (C*(1+n)^3)+drainBudget Aword+drainBudget (natBits k)+
  drainBudget u+drainBudget (RedundantGridTable.encode x)+100000*(1+n)^3+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget count.reverse (framed word).reverse+1 ≤
  100000000*(1+n)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^3)
 omega

private theorem raw_machine {q : ℕ} (R : TM0.Machine Symbol (Fin (q+1))) :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (C : ℕ) (Aword : Bits) (k : ℕ) (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending count : Bits),
 let word:=input Aword k u x pending
 Runs R pending count (C*(1+word.length)^3) (C*(1+word.length)^3) →
 count.length ≤ 2*word.length+1 →
 Runs M word (outputWord word count) (coef*sizeBudget C word.length) (coef*sizeBudget C word.length) := by
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program R) rawSlot outputSlot
 refine ⟨states,coef,M,hcoef,?_⟩
 intro C Aword k u x pending count
 dsimp only
 intro hcount hc
 let word:=input Aword k u x pending
 obtain ⟨ticks,hr,hcost⟩:=source_exec R Aword k u x pending count
  (C*(1+word.length)^3) (C*(1+word.length)^3) hcount
 have hh:=hM word (outputWord word count) ticks default hr
 have hb:=budget_bound Aword k u x pending count C hc
 change budget Aword k u x pending count (C*(1+word.length)^3) ≤ sourceSize C word.length at hb
 have ho:=output_length word count hc
 have hfee:(1+word.length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program R) ticks (TM2.init rawSlot word.reverse)+
  (1+(outputWord word count).length)^2 ≤ sizeBudget C word.length := by
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program R) ticks (TM2.init rawSlot word.reverse) ≤
   budget Aword k u x pending count (C*(1+word.length)^3) at hcost
  have hp:(1+(outputWord word count).length)^2 ≤ (1+5*word.length+2)^2 := by
   simpa only [Nat.add_assoc] using Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
  unfold sizeBudget
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hfee) (Nat.mul_le_mul_left coef hfee)

/-- A single fixed machine derives the pending count from the actual whole
canonical State. Its cached incumbent score is part of that State; no current
score, count, binary denominator, framing header or child run is supplied. -/
theorem raw_prepare :
 ∃ (states Ccount coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<Ccount ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
 Runs M (PellScoredScanState.encode k A s)
  (natBits s.pending.length++framed (PellScoredScanState.encode k A s))
  (coef*sizeBudget Ccount (PellScoredScanState.encode k A s).length)
  (coef*sizeBudget Ccount (PellScoredScanState.encode k A s).length) := by
 obtain ⟨q,Ccount,R,hCcount,hR⟩:=PaidPellTokenCount.pell_count
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_machine R
 refine ⟨states,Ccount,coef,M,hCcount,hcoef,?_⟩
 intro k A s
 let pending:=PellScoredScanState.pendingWord s.pending
 let u:=PaidScoredRecordUpdate.indexedInput k A s.incumbent
 let x:=RedundantPellSelection.scores k A s.incumbent
 let word:=input (MatrixCodec.encode A) k u x pending
 have hi:word=PellScoredScanState.encode k A s:=by
  simp only [word,PaidPellScanStateInput.input,PaidScoredRecordInput.input,
   PellScoredScanState.encode,PellScoredScanState.record,PaidScoredRecordSelection.record,
   pending,u,x,List.append_assoc]
 have hp:pending.length ≤ word.length:=(component_lengths (MatrixCodec.encode A) k u x pending).2.2.2.2
 have htime:=Nat.mul_le_mul_left Ccount (Nat.pow_le_pow_left (Nat.add_le_add_left hp 1) 3)
 have hcount:=runs_mono (hR k s.pending) htime htime
 have hout:=PaidPellTokenCount.output_length_bound (s.pending.map PaidPellTokenCount.ofIndex)
 rw [PaidPellTokenCount.input_indices,List.length_map] at hout
 have hc:(natBits s.pending.length).length ≤ 2*word.length+1:=by
  change (natBits s.pending.length).length ≤ 2*pending.length+1 at hout
  omega
 have h:=hM Ccount (MatrixCodec.encode A) k u x pending (natBits s.pending.length) hcount hc
 change Runs M word (natBits s.pending.length++framed word)
  (coef*sizeBudget Ccount word.length) (coef*sizeBudget Ccount word.length) at h
 rw [hi] at h
 exact h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellCountedScanInput

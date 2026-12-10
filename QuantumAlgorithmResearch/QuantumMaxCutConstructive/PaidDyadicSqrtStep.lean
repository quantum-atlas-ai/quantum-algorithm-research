import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtCandidates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtGuardData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Complete actual dyadic square-root source step. The original six fields
are parsed, affine candidates and the comparison input are physically produced,
and the returned singleton flag chooses a real drain and output packing path.
Only this generic source has fixed-child execution hypotheses. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtStep
inductive CopyPhase where | fraction | odd | denominator deriving DecidableEq,Fintype
inductive Slot where
 | front (j : PaidDyadicSqrtInput.Slot) | candidates (j : PaidDyadicSqrtCandidates.Slot)
 | copy (p : CopyPhase) (j : PaidWordCopy.Slot) | guardPack (j : PaidIndexedScoreInputPack.Slot)
 | guardCall (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | outputPack (b : Bool) (j : PaidIndexedScoreInputPack.Slot)
 | guardInput | flag | output
 deriving DecidableEq,Fintype
inductive Label (q20 q21 qG : ℕ) where
 | front (l : PaidDyadicSqrtInput.Label) | candidates (l : PaidDyadicSqrtCandidates.Label q20 q21)
 | copy (p : CopyPhase) (l : PaidWordCopy.Label) | guardPack (l : PaidIndexedScoreInputPack.Label)
 | guardCall (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qG) | branch | drain (b : Bool) (l : Fin 1)
 | outputPack (b : Bool) (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (q20 q21 qG : ℕ) : Inhabited (Label q20 q21 qG) := ⟨.front default⟩
abbrev Local := PaidDyadicSqrtInput.Local × PaidDyadicSqrtCandidates.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (q20 q21 qG : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q20 q21 qG) Local
abbrev rawSlot : Slot := .front PaidDyadicSqrtInput.rawSlot
abbrev outputSlot : Slot := .output
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidDyadicSqrtInput.Local) : Local := (w,v.2)
def getCandidates (v : Local) := v.2.1
def putCandidates (v : Local) (w : PaidDyadicSqrtCandidates.Local) : Local := (v.1,w,v.2.2)
def getGuard (v : Local) := v.2.2
def putGuard (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def getIO (v : Local) := v.2.1.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,(v.2.1.1,w),v.2.2)
def candidatesCode : PaidDyadicSqrtCandidates.Slot→Slot
 | .fraction=>.front PaidDyadicSqrtInput.qSlot | .lower=>.front PaidDyadicSqrtInput.lowerSlot
 | .denominator=>.front PaidDyadicSqrtInput.denominatorSlot | j=>.candidates j
def sourceSlot : CopyPhase→Slot
 | .fraction=>.front PaidDyadicSqrtInput.qSlot
 | .odd=>.candidates PaidDyadicSqrtCandidates.oddSlot
 | .denominator=>.candidates PaidDyadicSqrtCandidates.doubleDenominatorSlot
def copyCode (p : CopyPhase) : PaidWordCopy.Slot→Slot | .source=>sourceSlot p | j=>.copy p j
def guardPackCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.copy .fraction .output | .precision=>.copy .odd .output
 | .coordinates=>.copy .denominator .output | .output=>.guardInput | j=>.guardPack j
def guardCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.guardInput | .output=>.flag | j=>.guardCall j
def loserSlot (b : Bool) : Slot := if b then .candidates PaidDyadicSqrtCandidates.oddSlot else .candidates PaidDyadicSqrtCandidates.evenSlot
def outputPackCode (b : Bool) : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front PaidDyadicSqrtInput.qSlot
 | .precision=>if b then .candidates PaidDyadicSqrtCandidates.evenSlot else .candidates PaidDyadicSqrtCandidates.oddSlot
 | .coordinates=>.candidates PaidDyadicSqrtCandidates.doubleDenominatorSlot
 | .output=>.output | j=>.outputPack b j
def afterCopy {q20 q21 qG : ℕ} : CopyPhase→Label q20 q21 qG
 | .fraction=>.copy .odd default | .odd=>.copy .denominator default | .denominator=>.guardPack default

def program {q20 q21 qG : ℕ}
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1)))
 (G : TM0.Machine Symbol (Fin (qG+1))) : Label q20 q21 qG→TM2.Stmt (fun _ : Slot=>Bool) (Label q20 q21 qG) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.candidates default) getFront putFront (PaidDyadicSqrtInput.program l)
 | .candidates l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt candidatesCode Label.candidates (.copy .fraction default) getCandidates putCandidates (PaidDyadicSqrtCandidates.program M20 M21 l)
 | .copy p l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode p) (Label.copy p) (afterCopy p) getIO putIO (PaidWordCopy.program l)
 | .guardPack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt guardPackCode Label.guardPack (.guardCall default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .guardCall l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt guardCode Label.guardCall .branch getGuard putGuard (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program G l)
 | .branch=>.pop .flag putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain true 0)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain false 0))))
 | .drain b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>loserSlot b) (Label.drain b) (.outputPack b default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .outputPack b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (outputPackCode b) (Label.outputPack b) .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 fraction : Bits
 lower : Bits
 denominator : Bits
 even : Bits
 odd : Bits
 doubled : Bits
 copies : CopyPhase→Bits
 guardInput : Bits
 flag : Bits
 output : Bits

def empty : Store:=⟨[],[],[],[],[],[],[],fun _=>[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>PaidDyadicSqrtInput.state X.raw [] []
    (fun i=>if i=4 then X.lower else if i=5 then X.denominator else []) X.fraction j
 | .candidates j=>PaidDyadicSqrtCandidates.state [] [] [] [] X.even X.odd X.doubled j
 | .copy p j=>match j with | .output=>X.copies p | _=>[]
 | .guardInput=>X.guardInput | .flag=>X.flag | .output=>X.output | _=>[]
def input:=PaidDyadicSqrtInput.input
def initial {q20 q21 qG : ℕ} (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Config q20 q21 qG:=TM2.init rawSlot (input q a b).reverse
def flag (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := DyadicSqrtGuardData.flag q (2*a+1) (2*b)
def chosen (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := if flag q a b then 2*a else 2*a+1
def output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) := RedundantGridTable.encode q++(natBits (chosen q a b)++natBits (2*b))
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def drainFee (word : Bits) := word.length^2+3*word.length+3

def budget (c20 c21 : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b guardTime : ℕ) :=
 PaidDyadicSqrtInput.budget q a b+PaidDyadicSqrtCandidates.budget c20 c21 a b+
 PaidWordCopy.budget (RedundantGridTable.encode q)+PaidWordCopy.budget (natBits (2*a+1))+PaidWordCopy.budget (natBits (2*b))+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits (2*a+1)) (natBits (2*b)) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (DyadicSqrtGuardData.input q (2*a+1) (2*b)).length guardTime+20+
 drainFee (natBits (2*a))+drainFee (natBits (2*a+1))+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits (2*a)) (natBits (2*b)) []+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits (2*a+1)) (natBits (2*b)) []+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {q20 q21 qG : ℕ}
    (M20 : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q20+1))) (M21 : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q21+1)))
    (G : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qG+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label q20 q21 qG) (ret : Label q20 q21 qG) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program M20 M21 G (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program M20 M21 G) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem candidatesCode_inj : Function.Injective candidatesCode := by
 intro a b h;cases a <;> cases b <;> simp_all [candidatesCode,PaidDyadicSqrtInput.qSlot,PaidDyadicSqrtInput.lowerSlot,PaidDyadicSqrtInput.denominatorSlot]
private theorem copyCode_inj (p : CopyPhase) : Function.Injective (copyCode p) := by
 intro a b h;cases p <;> cases a <;> cases b <;> simp_all [copyCode,sourceSlot]
private theorem guardPackCode_inj : Function.Injective guardPackCode := by
 intro a b h;cases a <;> cases b <;> simp_all [guardPackCode]
private theorem guardCode_inj : Function.Injective guardCode := by
 intro a b h;cases a <;> cases b <;> simp_all [guardCode]
private theorem outputPackCode_inj (b : Bool) : Function.Injective (outputPackCode b) := by
 intro a c h;cases b <;> cases a <;> cases c <;> simp_all [outputPackCode]

section Execution
variable {q20 q21 qG : ℕ}
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1)))
 (G : TM0.Machine Symbol (Fin (qG+1)))

def fronted (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Store :=
 {empty with fraction:=(RedundantGridTable.encode q).reverse,lower:=(natBits a).reverse,denominator:=(natBits b).reverse}

theorem front_call (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) (initial q a b)
  ⟨some (.candidates default),default,state (fronted q a b)⟩ (PaidDyadicSqrtInput.budget q a b) := by
 refine lift M20 M21 G Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.candidates default)
  getFront putFront (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidDyadicSqrtInput.program (fun _=>rfl) (initial (q20:=q20) (q21:=q21) (qG:=qG) q a b).stk (state (fronted q a b))
  (PaidDyadicSqrtInput.initial q a b).stk (PaidDyadicSqrtInput.finalState q a b)
  default default _ (PaidDyadicSqrtInput.source_exec q a b) ?_ ?_ ?_
 · intro j
   by_cases h:j=PaidDyadicSqrtInput.rawSlot
   · subst j;simp [initial,TM2.init,rawSlot,PaidDyadicSqrtInput.initial,input]
   · simp [initial,TM2.init,rawSlot,PaidDyadicSqrtInput.initial,h]
 · intro j;cases j with
   | field i=>fin_cases i <;> rfl
   | pack i=>cases i <;> rfl
   | _=>rfl
 · intro j hj;cases j with
   | front j=>exact (hj j rfl).elim
   | candidates j=>cases j with
     | even w k=>cases w <;> cases k <;> rfl
     | odd k=>cases k <;> rfl
     | copy k=>cases k <;> rfl
     | _=>rfl
   | copy p j=>cases j <;> rfl
   | _=>rfl

def candidated (X : Store) (even odd doubled : Bits) : Store :=
 {X with lower:=[],denominator:=[],even:=even.reverse,odd:=odd.reverse,doubled:=doubled.reverse}

theorem candidates_call (c20 c21 : ℕ)
 (h20:∀ n,Runs M20 (natBits n) (natBits (2*n)) (c20*(1+(natBits n).length)^3) (c20*(1+(natBits n).length)^3))
 (h21:∀ n,Runs M21 (natBits n) (natBits (2*n+1)) (c21*(1+(natBits n).length)^3) (c21*(1+(natBits n).length)^3))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.candidates default),default,state (fronted q a b)⟩
  ⟨some (.copy .fraction default),default,state (candidated (fronted q a b) (natBits (2*a)) (natBits (2*a+1)) (natBits (2*b)))⟩
  (PaidDyadicSqrtCandidates.budget c20 c21 a b) := by
 refine lift M20 M21 G candidatesCode candidatesCode_inj Label.candidates (.copy .fraction default)
  getCandidates putCandidates (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  (PaidDyadicSqrtCandidates.program M20 M21) (fun _=>rfl) _ _
  (PaidDyadicSqrtCandidates.initial (q20:=q20) (q21:=q21) q a b).stk (PaidDyadicSqrtCandidates.finalState q a b)
  default default _ (PaidDyadicSqrtCandidates.source_exec M20 M21 c20 c21 h20 h21 q a b) ?_ ?_ ?_
 · intro j;cases j with
   | even w k=>cases w <;> cases k <;> rfl
   | odd k=>cases k <;> rfl
   | copy k=>cases k <;> rfl
   | _=>rfl
 · intro j;cases j with
   | even w k=>cases w <;> cases k <;> rfl
   | odd k=>cases k <;> rfl
   | copy k=>cases k <;> rfl
   | _=>rfl
 · intro j hj;cases j with
   | front j=>cases j with
     | field i=>fin_cases i <;> first | rfl | exact (hj .lower rfl).elim | exact (hj .denominator rfl).elim
     | pack k=>cases k <;> rfl
     | _=>rfl
   | candidates j=>cases j with
     | even w k=>exact (hj (.even w k) rfl).elim
     | odd k=>exact (hj (.odd k) rfl).elim
     | copy k=>exact (hj (.copy k) rfl).elim
     | _=>rfl
   | _=>rfl

def copied (X : Store) (p : CopyPhase) (word : Bits) : Store := {X with copies:=Function.update X.copies p word.reverse}

theorem copy_call (X : Store) (p : CopyPhase) (word : Bits)
 (hs:state X (sourceSlot p)=word.reverse) (he:X.copies p=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.copy p default),default,state X⟩
  ⟨some (afterCopy p),default,state (copied X p word)⟩ (PaidWordCopy.budget word) := by
 refine lift M20 M21 G (copyCode p) (copyCode_inj p) (Label.copy p) (afterCopy p) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  _ _ (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word) default default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro j;cases j with
   | source=>exact hs
   | output=>exact he
   | _=>rfl
 · intro j;cases j with
   | source=>cases p <;> simpa [state,copyCode,sourceSlot,copied,PaidWordCopy.finalState,PaidWordCopy.state] using hs
   | _=>simp [copyCode,state,copied,PaidWordCopy.finalState,PaidWordCopy.state]
 · intro j hj;cases j with
   | copy p' j=>cases j with
     | output=>
       have h:p'≠p:=fun h=>hj .output (by subst p';rfl)
       simp [state,copied,h]
     | _=>rfl
   | _=>rfl

def guardPacked (X : Store) (word : Bits) : Store := {X with copies:=fun _=>[],guardInput:=word.reverse}

theorem guard_pack_call (X : Store) (qword odd doubled : Bits)
 (hq:X.copies .fraction=qword.reverse) (ho:X.copies .odd=odd.reverse) (hd:X.copies .denominator=doubled.reverse)
 (he:X.guardInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.guardPack default),default,state X⟩
  ⟨some (.guardCall default),default,state (guardPacked X (qword++(odd++doubled)))⟩
  (PaidIndexedScoreInputPack.budget qword odd doubled []) := by
 refine lift M20 M21 G guardPackCode guardPackCode_inj Label.guardPack (.guardCall default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  _ _ (PaidIndexedScoreInputPack.initial qword odd doubled []).stk (PaidIndexedScoreInputPack.finalState qword odd doubled [])
  default default _ (PaidIndexedScoreInputPack.source_exec qword odd doubled []) ?_ ?_ ?_
 · intro j;cases j with
   | target=>exact hq
   | precision=>exact ho
   | coordinates=>exact hd
   | output=>exact he
   | _=>rfl
 · intro j;cases j with
   | output=>simp [guardPackCode,state,guardPacked,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
   | _=>rfl
 · intro j hj;cases j with
   | copy p j=>cases j with
     | output=>cases p <;> first | exact (hj .target rfl).elim | exact (hj .precision rfl).elim | exact (hj .coordinates rfl).elim
     | _=>rfl
   | guardInput=>exact (hj .output rfl).elim
   | _=>rfl

def guarded (X : Store) (b : Bool) : Store := {X with guardInput:=[],flag:=[b]}

theorem guard_call (X : Store) (word : Bits) (b : Bool) (time space : ℕ)
 (hi:X.guardInput=word.reverse) (he:X.flag=[]) (h:Runs G word [b] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.guardCall default),default,state X⟩
  ⟨some .branch,default,state (guarded X b)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift M20 M21 G guardCode guardCode_inj Label.guardCall .branch getGuard putGuard
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program G) (fun _=>rfl)
  _ _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qG) word).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot [b]) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec G word [b] time space h) ?_ ?_ ?_
 · intro j;cases j with
   | raw=>exact hi
   | output=>exact he
   | _=>rfl
 · intro j;cases j <;> simp [guardCode,state,guarded,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro j hj;cases j with
   | guardInput=>exact (hj .raw rfl).elim
   | flag=>exact (hj .output rfl).elim
   | _=>rfl

def branched (X : Store) : Store := {X with flag:=[]}

theorem branch_call (X : Store) (b : Bool) (h:X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some .branch,default,state X⟩
  ⟨some (.drain b 0),default,state (branched X)⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,getIO,h,branched]
   all_goals constructor
   all_goals first | rfl | (funext j;cases j <;> rfl)
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h,putIO,getIO]

def drained (X : Store) (b : Bool) : Store := if b then {X with odd:=[]} else {X with even:=[]}

theorem drain_call (X : Store) (b : Bool) (word : Bits) (h:state X (loserSlot b)=word.reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.drain b 0),default,state X⟩
  ⟨some (.outputPack b default),default,state (drained X b)⟩ (drainFee word) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run word.reverse (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock word.reverse (getIO default)
 simp only [List.length_reverse] at hc
 refine lift M20 M21 G (fun _ : Fin 1=>loserSlot b) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain b) (.outputPack b default) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) _ _ _ _ 0 none _ ⟨word.length+1,by simpa only [List.length_reverse] using hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;exact h
 · intro j;fin_cases j;cases b <;> rfl
 · intro j hj;cases b <;> cases j with
   | candidates j=>cases j with
     | even w k=>cases w <;> cases k <;> first | rfl | exact (hj 0 rfl).elim
     | odd k=>cases k <;> first | rfl | exact (hj 0 rfl).elim
     | copy k=>cases k <;> rfl
     | _=>rfl
   | _=>rfl

def outputPacked (X : Store) (b : Bool) (word : Bits) : Store :=
 {X with fraction:=[],even:=if b then [] else X.even,odd:=if b then X.odd else [],doubled:=[],output:=word.reverse}

theorem output_pack_call (X : Store) (b : Bool) (qword candidate doubled : Bits)
 (hq:X.fraction=qword.reverse) (ha:(if b then X.even else X.odd)=candidate.reverse)
 (hd:X.doubled=doubled.reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some (.outputPack b default),default,state X⟩
  ⟨some .done,default,state (outputPacked X b (qword++(candidate++doubled)))⟩
  (PaidIndexedScoreInputPack.budget qword candidate doubled []) := by
 refine lift M20 M21 G (outputPackCode b) (outputPackCode_inj b) (Label.outputPack b) .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  _ _ (PaidIndexedScoreInputPack.initial qword candidate doubled []).stk (PaidIndexedScoreInputPack.finalState qword candidate doubled [])
  default default _ (PaidIndexedScoreInputPack.source_exec qword candidate doubled []) ?_ ?_ ?_
 · intro j;cases j with
   | target=>exact hq
   | precision=>cases b <;> exact ha
   | coordinates=>exact hd
   | output=>exact he
   | _=>rfl
 · intro j;cases j with
   | output=>simp [outputPackCode,state,outputPacked,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
   | precision=>cases b <;> rfl
   | _=>rfl
 · intro j hj;cases b <;> cases j with
   | front j=>cases j with
     | pack k=>cases k <;> first | rfl | exact (hj .target rfl).elim
     | _=>rfl
   | candidates j=>cases j with
     | even w k=>cases w <;> cases k <;> first | rfl | exact (hj .precision rfl).elim | exact (hj .coordinates rfl).elim
     | odd k=>cases k <;> first | rfl | exact (hj .precision rfl).elim
     | copy k=>cases k <;> rfl
     | _=>rfl
   | output=>exact (hj .output rfl).elim
   | _=>rfl
end Execution

private theorem state_output (word : Bits) : state {empty with output:=word.reverse}=finalState word := by
 funext j;cases j with
 | front j=>cases j with
   | field i=>fin_cases i <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
   | pack i=>cases i <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
   | _=>simp [state,empty,finalState,outputSlot,PaidDyadicSqrtInput.state]
 | candidates j=>cases j with
   | even w k=>cases w <;> cases k <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtCandidates.state]
   | odd k=>cases k <;> simp [state,empty,finalState,outputSlot,PaidDyadicSqrtCandidates.state]
   | copy k=>cases k <;> simp [state,finalState,outputSlot,PaidDyadicSqrtCandidates.state]
   | _=>simp [state,finalState,outputSlot,PaidDyadicSqrtCandidates.state]
 | copy p j=>cases j <;> simp [state,empty,finalState,outputSlot]
 | _=>simp [state,empty,finalState,outputSlot]

private theorem fee_bound (spent d0 d1 p0 p1 chosenDrain chosenPack : ℕ)
 (hd:chosenDrain ≤ d0+d1) (hp:chosenPack ≤ p0+p1) :
 spent+chosenDrain+chosenPack+1 ≤ spent+d0+d1+p0+p1+1 := by omega

theorem source_exec {q20 q21 qG : ℕ}
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1)))
 (G : TM0.Machine Symbol (Fin (qG+1))) (c20 c21 : ℕ)
 (h20:∀ n,Runs M20 (natBits n) (natBits (2*n)) (c20*(1+(natBits n).length)^3) (c20*(1+(natBits n).length)^3))
 (h21:∀ n,Runs M21 (natBits n) (natBits (2*n+1)) (c21*(1+(natBits n).length)^3) (c21*(1+(natBits n).length)^3))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b guardTime guardSpace : ℕ)
 (hG:Runs G (DyadicSqrtGuardData.input q (2*a+1) (2*b)) [flag q a b] guardTime guardSpace) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) (initial q a b)
  ⟨none,default,finalState (output q a b)⟩ (budget c20 c21 q a b guardTime) := by
 let qw:=RedundantGridTable.encode q
 let ew:=natBits (2*a)
 let ow:=natBits (2*a+1)
 let dw:=natBits (2*b)
 let gw:=DyadicSqrtGuardData.input q (2*a+1) (2*b)
 let X0:=fronted q a b
 let X1:=candidated X0 ew ow dw
 let X2:=copied X1 .fraction qw
 let X3:=copied X2 .odd ow
 let X4:=copied X3 .denominator dw
 let X5:=guardPacked X4 gw
 let X6:=guarded X5 (flag q a b)
 let X7:=branched X6
 let X8:=drained X7 (flag q a b)
 let X9:=outputPacked X8 (flag q a b) (output q a b)
 let loser:=if flag q a b then ow else ew
 have e0:=front_call M20 M21 G q a b
 have e1:=candidates_call M20 M21 G c20 c21 h20 h21 q a b
 have e2:=copy_call M20 M21 G X1 .fraction qw rfl rfl
 have e3:=copy_call M20 M21 G X2 .odd ow rfl rfl
 have e4:=copy_call M20 M21 G X3 .denominator dw rfl rfl
 have e5:=guard_pack_call M20 M21 G X4 qw ow dw rfl rfl rfl rfl
 have e6:=guard_call M20 M21 G X5 gw (flag q a b) guardTime guardSpace rfl rfl hG
 have e7:=branch_call M20 M21 G X6 (flag q a b) rfl
 have e8:=drain_call M20 M21 G X7 (flag q a b) loser (by
  cases hg:flag q a b <;> simp only [loser,loserSlot,hg,if_true] <;> rfl)
 have e9:=output_pack_call M20 M21 G X8 (flag q a b) qw (natBits (chosen q a b)) dw
  (by cases hg:flag q a b <;> simp only [X8,drained,hg,if_true] <;> rfl)
  (by cases hg:flag q a b <;> simp only [X8,drained,chosen,hg,if_true] <;> rfl)
  (by cases hg:flag q a b <;> simp only [X8,drained,hg,if_true] <;> rfl)
  (by cases hg:flag q a b <;> simp only [X8,drained,hg,if_true] <;> rfl)
 have hx:X9={empty with output:=(output q a b).reverse} := by
  cases hg:flag q a b <;>
   simp only [X9,outputPacked,X8,drained,hg,if_false,if_true,X7,branched,X6,guarded,X5,guardPacked,
    X4,copied,X3,X2,X1,candidated,X0,fronted,empty,Bool.false_eq_true]
 have hf:state X9=finalState (output q a b):=by rw [hx];exact state_output _
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) ⟨some .done,default,state X9⟩
  ⟨none,default,state X9⟩ 1:=⟨1,rfl,le_rfl⟩
 have e01:=e0.trans e1
 have e02:=e01.trans e2
 have e03:=e02.trans e3
 have e04:=e03.trans e4
 have e05:=e04.trans e5
 have e06:=e05.trans e6
 have e07:=e06.trans e7
 have e08:=e07.trans e8
 have e09:=e08.trans e9
 have ee:=e09.trans ed
 let spent:=PaidDyadicSqrtInput.budget q a b+PaidDyadicSqrtCandidates.budget c20 c21 a b+
  PaidWordCopy.budget qw+PaidWordCopy.budget ow+PaidWordCopy.budget dw+
  PaidIndexedScoreInputPack.budget qw ow dw []+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget gw.length guardTime+20
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21 G) (initial q a b) ⟨none,default,state X9⟩
  (spent+drainFee loser+PaidIndexedScoreInputPack.budget qw (natBits (chosen q a b)) dw []+1) at ee
 rw [hf] at ee
 apply ee.mono
 have hd:drainFee loser ≤ drainFee ew+drainFee ow := by
  cases hg:flag q a b
  · simpa only [loser,hg,Bool.false_eq_true,if_false] using (Nat.le_add_right (drainFee ew) (drainFee ow))
  · simpa only [loser,hg,if_true] using (Nat.le_add_left (drainFee ow) (drainFee ew))
 have hp:PaidIndexedScoreInputPack.budget qw (natBits (chosen q a b)) dw [] ≤
  PaidIndexedScoreInputPack.budget qw ew dw []+PaidIndexedScoreInputPack.budget qw ow dw [] := by
  cases hg:flag q a b
  · simpa only [chosen,hg,Bool.false_eq_true,if_false,ow] using
     (Nat.le_add_left (PaidIndexedScoreInputPack.budget qw ow dw []) (PaidIndexedScoreInputPack.budget qw ew dw []))
  · simpa only [chosen,hg,if_true,ew] using
     (Nat.le_add_right (PaidIndexedScoreInputPack.budget qw ew dw []) (PaidIndexedScoreInputPack.budget qw ow dw []))
 exact fee_bound spent _ _ _ _ _ _ hd hp

theorem output_eq_step (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 output q a b=DyadicSqrtData.encode q (DyadicSqrtData.step q (a,b)) := by
 simp only [output,chosen,flag,DyadicSqrtGuardData.flag_eq_guard,DyadicSqrtData.encode,DyadicSqrtData.step]

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtStep

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStatePack
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A physical scan initializer from the original matrix-and-precision word.
The denominator output feeds enumeration. Paid copies preserve the original
context and precision while a literal zero-index input feeds retained scoring.
The final state pack consumes those originals and both actual child outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanInitializer
inductive Slot where
  | front (k : PaidPellScanOriginalInput.Slot) | copy (precision : Bool) (k : PaidWordCopy.Slot)
  | den (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | enumerate (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | seed (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | assemble (k : PaidIndexedScoreInputPack.Slot) | pack (k : PaidPellScanStatePack.Slot)
  | pending | coordinates | sign
  deriving DecidableEq, Fintype
inductive CopyPhase where | den | target | seed deriving DecidableEq, Fintype
inductive Label (qD qE qS : ℕ) where
  | front (l : PaidPellScanOriginalInput.Label) | copy (phase : CopyPhase) (l : PaidWordCopy.Label)
  | den (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qD) | enumerate (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qE)
  | pending (l : Fin 1) | constants | assemble (l : PaidIndexedScoreInputPack.Label)
  | seed (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS) | pack (l : PaidPellScanStatePack.Label) | done
  deriving DecidableEq, Fintype
instance (qD qE qS : ℕ) : Inhabited (Label qD qE qS) := ⟨.front default⟩
abbrev Local := PaidPellScanOriginalInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol
abbrev Config (qD qE qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qD qE qS) Local
abbrev rawSlot : Slot := .front PaidPellScanOriginalInput.rawSlot
abbrev outputSlot : Slot := .pack PaidPellScanStatePack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellScanOriginalInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w)
def copyPrecision : CopyPhase→Bool | .target=>false | _=>true
def copyCode (s : Bool) : PaidWordCopy.Slot→Slot
  | .source=>.front (if s then PaidPellScanOriginalInput.precisionSlot else PaidPellScanOriginalInput.contextSlot)
  | k=>.copy s k
def denCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.copy true PaidWordCopy.outputSlot | k=>.den k
def enumCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.den Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.enumerate k
def pendingCode : Fin 2→Slot | 0=>.enumerate Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | _=>.pending
def assembleCode : PaidIndexedScoreInputPack.Slot→Slot
  | .target=>.copy false PaidWordCopy.outputSlot | .precision=>.copy true PaidWordCopy.outputSlot
  | .coordinates=>.coordinates | .sign=>.sign | k=>.assemble k
def seedCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.assemble PaidIndexedScoreInputPack.outputSlot | k=>.seed k
def packCode : PaidPellScanStatePack.Slot→Slot
  | .context=>.front PaidPellScanOriginalInput.contextSlot
  | .precision=>.front PaidPellScanOriginalInput.precisionSlot
  | .record=>.seed Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | .reader=>.pending | k=>.pack k
def afterCopy {qD qE qS : ℕ} : CopyPhase→Label qD qE qS
  | .den=>.den default | .target=>.copy .seed default | .seed=>.constants
def seedCoordinates : Bits:=natBits 0++natBits 0++natBits 0
def program {qD qE qS : ℕ}
    (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qD+1))) (E : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qE+1)))
    (S : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qS+1))) : Label qD qE qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qD qE qS) Local
  | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.copy .den default) getFront putFront (PaidPellScanOriginalInput.program l)
  | .copy phase l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode (copyPrecision phase)) (Label.copy phase) (afterCopy phase) getIO putIO (PaidWordCopy.program l)
  | .den l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt denCode Label.den (.enumerate default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R l)
  | .enumerate l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt enumCode Label.enumerate (.pending 0) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program E l)
  | .pending l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt pendingCode Label.pending (.copy .target default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .constants=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .coordinates seedCoordinates (.push .sign (fun _=>false) (.goto (fun _=>.assemble default)))
  | .assemble l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt assembleCode Label.assemble (.seed default) getIO putIO (PaidIndexedScoreInputPack.program l)
  | .seed l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt seedCode Label.seed (.pack default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
  | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidPellScanStatePack.program l)
  | .done=>.load (fun _=>default) .halt

structure Store where
  raw : Bits
  context : Bits
  precision : Bits
  copied : Bool→Bits
  denominator : Bits
  enumeration : Bits
  pending : Bits
  coordinates : Bits
  sign : Bits
  current : Bits
  record : Bits
  output : Bits
def empty : Store:=⟨[],[],[],fun _=>[],[],[],[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
  | .front k=>match k with
    | .context=>X.context | .precision=>X.precision | .parse .raw=>X.raw | _=>[]
  | .copy s k=>match k with | .output=>X.copied s | _=>[]
  | .den k=>match k with | .output=>X.denominator | _=>[]
  | .enumerate k=>match k with | .output=>X.enumeration | _=>[]
  | .seed k=>match k with | .output=>X.record | _=>[]
  | .assemble k=>match k with | .output=>X.current | _=>[]
  | .pack k=>match k with | .output=>X.output | _=>[]
  | .pending=>X.pending | .coordinates=>X.coordinates | .sign=>X.sign
abbrev input := PaidPellScanOriginalInput.input
def initial {qD qE qS : ℕ} (A : MatrixCodec.Matrix) (k : ℕ) : Config qD qE qS :=
  TM2.init rawSlot (input A k).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def seedWord (A : MatrixCodec.Matrix) (k : ℕ) :=
  PaidIndexedScoreInputPack.outputWord (MatrixCodec.encode A) (natBits k) seedCoordinates [false]
def budget (A : MatrixCodec.Matrix) (k : ℕ) (qWord pending seedRecord : Bits)
    (denTime enumTime seedTime : ℕ) :=
  PaidPellScanOriginalInput.budget A k+2*PaidWordCopy.budget (natBits k)+PaidWordCopy.budget (MatrixCodec.encode A)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length denTime+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget qWord.length enumTime+
  20*(1+pending.length)^2+50+
  PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits k) seedCoordinates [false]+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (seedWord A k).length seedTime+
  PaidPellScanStatePack.budget (MatrixCodec.encode A) (natBits k) seedRecord pending+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qD qE qS : ℕ}
    (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qD+1))) (E : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qE+1)))
    (S : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qS+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qD qE qS) (ret : Label qD qE qS) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program R E S (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program R E S) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_injective (s : Bool) : Function.Injective (copyCode s) := by
  intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem denCode_injective : Function.Injective denCode := by
  intro a b h;cases a <;> cases b <;> simp_all [denCode]
private theorem enumCode_injective : Function.Injective enumCode := by
  intro a b h;cases a <;> cases b <;> simp_all [enumCode]
private theorem pendingCode_injective : Function.Injective pendingCode := by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [pendingCode]
private theorem assembleCode_injective : Function.Injective assembleCode := by
  intro a b h;cases a <;> cases b <;> simp_all [assembleCode]
private theorem seedCode_injective : Function.Injective seedCode := by
  intro a b h;cases a <;> cases b <;> simp_all [seedCode]
private theorem packCode_injective : Function.Injective packCode := by
  intro a b h;cases a <;> cases b <;> simp_all [packCode]

section Execution
variable {qD qE qS : ℕ}
  (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qD+1))) (E : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qE+1)))
  (S : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qS+1)))

def fronted (A : MatrixCodec.Matrix) (k : ℕ) : Store :=
  {empty with context:=(MatrixCodec.encode A).reverse,precision:=(natBits k).reverse}
theorem front_call (A : MatrixCodec.Matrix) (k : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) (initial A k) ⟨some (.copy .den default),default,state (fronted A k)⟩
      (PaidPellScanOriginalInput.budget A k) := by
  let X : Store:={empty with raw:=(input A k).reverse}
  have e:=lift R E S Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.copy .den default) getFront putFront
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanOriginalInput.program (fun _=>rfl)
    (state X) (state (fronted A k)) (PaidPellScanOriginalInput.initial A k).stk
    (PaidPellScanOriginalInput.finalState A k) default default _ (PaidPellScanOriginalInput.source_exec A k)
    (by intro j;cases j with
      | parse j=>cases j <;> simp [state,X,PaidPellScanOriginalInput.initial,TM2.init,PaidPellScanOriginalInput.rawSlot]
      | _=>simp [state,X,empty,PaidPellScanOriginalInput.initial,TM2.init,PaidPellScanOriginalInput.rawSlot])
    (by intro j;cases j with
      | parse j=>cases j <;> rfl
      | _=>rfl)
    (by intro j hj;cases j with
      | front j=>exact (hj j rfl).elim
      | _=>rfl)
  have hi : initial (qD:=qD) (qE:=qE) (qS:=qS) A k=⟨some (.front default),default,state X⟩ := by
    unfold initial TM2.init
    congr 1
    funext j
    cases j with
    | front j=>cases j with
      | parse j=>cases j <;> simp [state,X,rawSlot,PaidPellScanOriginalInput.rawSlot]
      | _=>simp [state,X,empty,rawSlot,PaidPellScanOriginalInput.rawSlot]
    | copy b j=>cases j <;> simp [state,X,empty,rawSlot]
    | den j=>cases j <;> simp [state,X,empty,rawSlot]
    | enumerate j=>cases j <;> simp [state,X,empty,rawSlot]
    | seed j=>cases j <;> simp [state,X,empty,rawSlot]
    | assemble j=>cases j <;> simp [state,X,empty,rawSlot]
    | pack j=>cases j <;> simp [state,X,empty,rawSlot]
    | _=>simp [state,X,empty,rawSlot]
  rw [hi]
  have hdefault : putFront (default : Local) default = default := rfl
  simpa only [hdefault] using e

theorem copy_call (X : Store) (phase : CopyPhase) (word : Bits)
    (hw:(if copyPrecision phase then X.precision else X.context)=word.reverse)
    (he:X.copied (copyPrecision phase)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.copy phase default),default,state X⟩
      ⟨some (afterCopy phase),default,state {X with copied:=Function.update X.copied (copyPrecision phase) word.reverse}⟩
      (PaidWordCopy.budget word) := by
  let b:=copyPrecision phase
  have e:=lift R E S (copyCode b) (copyCode_injective b) (Label.copy phase) (afterCopy phase) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
    (state X) (state {X with copied:=Function.update X.copied b word.reverse})
    (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word) default default _ (PaidWordCopy.source_exec word)
    (by intro j;cases phase <;> cases j <;> simp_all [copyCode,copyPrecision,b,state,PaidWordCopy.initial,PaidWordCopy.state,
      PaidPellScanOriginalInput.contextSlot,PaidPellScanOriginalInput.precisionSlot])
    (by intro j;cases phase <;> cases j <;> simp_all [copyCode,copyPrecision,b,state,PaidWordCopy.finalState,PaidWordCopy.state,
      PaidPellScanOriginalInput.contextSlot,PaidPellScanOriginalInput.precisionSlot])
    (by intro j hj;cases j with
      | copy c j=>cases phase <;> cases c <;> cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault,b] using e

def denResult (X : Store) (qWord : Bits) : Store :=
  {X with copied:=Function.update X.copied true [],denominator:=qWord.reverse}
theorem den_call (X : Store) (word qWord : Bits) (time : ℕ)
    (hw:X.copied true=word.reverse) (he:X.denominator=[]) (h:Runs R word qWord time time) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.den default),default,state X⟩
      ⟨some (.enumerate default),default,state (denResult X qWord)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
  have e:=lift R E S denCode denCode_injective Label.den (.enumerate default) getCall putCall
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R) (fun _=>rfl)
    (state X) (state (denResult X qWord)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qD) word).stk
    (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot qWord.reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec R word qWord time time h)
    (by intro j;cases j <;> simp [state,denCode,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial,TM2.init,hw,he,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot,PaidWordCopy.outputSlot])
    (by intro j;cases j <;> simp [state,denCode,denResult,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot,PaidWordCopy.outputSlot])
    (by intro j hj;cases j with
      | copy c j=>cases c <;> cases j <;> first | exact (hj .raw rfl).elim | rfl
      | den j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putCall (default : Local) default = default := rfl
  simpa only [hdefault] using e

def enumResult (X : Store) (pending : Bits) : Store:={X with denominator:=[],enumeration:=pending.reverse}
theorem enum_call (X : Store) (qWord pending : Bits) (time : ℕ)
    (hw:X.denominator=qWord.reverse) (he:X.enumeration=[]) (h:Runs E qWord pending time time) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.enumerate default),default,state X⟩
      ⟨some (.pending 0),default,state (enumResult X pending)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget qWord.length time) := by
  have e:=lift R E S enumCode enumCode_injective Label.enumerate (.pending 0) getCall putCall
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program E) (fun _=>rfl)
    (state X) (state (enumResult X pending)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qE) qWord).stk
    (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot pending.reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec E qWord pending time time h)
    (by intro j;cases j <;> simp [state,enumCode,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial,TM2.init,hw,he,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j;cases j <;> simp [state,enumCode,enumResult,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj;cases j with
      | den j=>cases j <;> first | exact (hj .raw rfl).elim | rfl
      | enumerate j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putCall (default : Local) default = default := rfl
  simpa only [hdefault] using e

def pendingResult (X : Store) : Store:={X with enumeration:=[],pending:=X.enumeration.reverse}
theorem pending_call (X : Store) (he:X.pending=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.pending 0),default,state X⟩
      ⟨some (.copy .target default),default,state (pendingResult X)⟩ (20*(1+X.enumeration.length)^2) := by
  have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run X.enumeration [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock X.enumeration [] (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at hr hc
  have e:=lift R E S pendingCode pendingCode_injective Label.pending (.copy .target default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
    (state X) (state (pendingResult X)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair X.enumeration [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] X.enumeration.reverse) 0 default (20*(1+X.enumeration.length)^2)
    ⟨X.enumeration.length+1,hr,hc.le.trans (by nlinarith)⟩
    (by intro j;fin_cases j <;> simp [state,pendingCode,he,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j;fin_cases j <;> rfl)
    (by intro j hj;cases j with
      | enumerate j=>cases j <;> first | exact (hj 0 rfl).elim | rfl
      | pending=>exact (hj 1 rfl).elim
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def madeConstants (X : Store) : Store:={X with coordinates:=seedCoordinates.reverse,sign:=[false]}
theorem constants_call (X : Store) (hc:X.coordinates=[]) (hs:X.sign=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .constants,default,state X⟩
      ⟨some (.assemble default),default,state (madeConstants X)⟩ 50 := by
  refine ⟨1,?_,?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
    congr 2
    funext j
    cases j with
    | coordinates=>simp [state,hc,madeConstants]
    | sign=>simp [state,hs,madeConstants]
    | front j=>cases j with
      | parse j=>cases j <;> rfl
      | _=>rfl
    | copy b j=>cases j <;> rfl
    | den j=>cases j <;> rfl
    | enumerate j=>cases j <;> rfl
    | seed j=>cases j <;> rfl
    | assemble j=>cases j <;> rfl
    | pack j=>cases j <;> rfl
    | _=>rfl
  · have hz : (natBits 0).length=1:=rfl
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,state,hc,hs,seedCoordinates,hz]

def assembled (X : Store) (word : Bits) : Store :=
  {X with copied:=fun _=>[],coordinates:=[],sign:=[],current:=word.reverse}
theorem assemble_call (X : Store) (target precision : Bits)
    (ht:X.copied false=target.reverse) (hp:X.copied true=precision.reverse)
    (hc:X.coordinates=seedCoordinates.reverse) (hs:X.sign=[false]) (he:X.current=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.assemble default),default,state X⟩
      ⟨some (.seed default),default,state (assembled X (PaidIndexedScoreInputPack.outputWord target precision seedCoordinates [false]))⟩
      (PaidIndexedScoreInputPack.budget target precision seedCoordinates [false]) := by
  have e:=lift R E S assembleCode assembleCode_injective Label.assemble (.seed default) getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
    (state X) (state (assembled X (PaidIndexedScoreInputPack.outputWord target precision seedCoordinates [false])))
    (PaidIndexedScoreInputPack.initial target precision seedCoordinates [false]).stk
    (PaidIndexedScoreInputPack.finalState target precision seedCoordinates [false]) default default _
    (PaidIndexedScoreInputPack.source_exec target precision seedCoordinates [false])
    (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;>
      simp [state,assembleCode,ht,hp,hc,hs,he,PaidWordCopy.outputSlot])
    (by intro j;cases j <;> simp [state,assembleCode,assembled,PaidIndexedScoreInputPack.finalState,
      PaidIndexedScoreInputPack.outputSlot,PaidWordCopy.outputSlot])
    (by intro j hj;cases j with
      | coordinates=>exact (hj .coordinates rfl).elim
      | sign=>exact (hj .sign rfl).elim
      | copy b j=>cases b <;> cases j <;> first | exact (hj .target rfl).elim | exact (hj .precision rfl).elim | rfl
      | assemble j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e

def seedResult (X : Store) (record : Bits) : Store:={X with current:=[],record:=record.reverse}
theorem seed_call (X : Store) (word record : Bits) (time : ℕ)
    (hw:X.current=word.reverse) (he:X.record=[]) (h:Runs S word record time time) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.seed default),default,state X⟩
      ⟨some (.pack default),default,state (seedResult X record)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
  have e:=lift R E S seedCode seedCode_injective Label.seed (.pack default) getCall putCall
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S) (fun _=>rfl)
    (state X) (state (seedResult X record)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qS) word).stk
    (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot record.reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec S word record time time h)
    (by intro j;cases j <;> simp [state,seedCode,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial,TM2.init,hw,he,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot,PaidIndexedScoreInputPack.outputSlot])
    (by intro j;cases j <;> simp [state,seedCode,seedResult,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot,PaidIndexedScoreInputPack.outputSlot])
    (by intro j hj;cases j with
      | assemble j=>cases j <;> first | exact (hj .raw rfl).elim | rfl
      | seed j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putCall (default : Local) default = default := rfl
  simpa only [hdefault] using e

def packed (X : Store) (word : Bits) : Store :=
  {X with context:=[],precision:=[],record:=[],pending:=[],output:=word.reverse}
theorem pack_call (X : Store) (context precision record pending : Bits)
    (hc:X.context=context.reverse) (hp:X.precision=precision.reverse)
    (hr:X.record=record.reverse) (ht:X.pending=pending) (he:X.output=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.pack default),default,state X⟩
      ⟨some .done,default,state (packed X (PaidPellScanStatePack.outputWord context precision record pending))⟩
      (PaidPellScanStatePack.budget context precision record pending) := by
  have e:=lift R E S packCode packCode_injective Label.pack .done getIO putIO
    (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanStatePack.program (fun _=>rfl)
    (state X) (state (packed X (PaidPellScanStatePack.outputWord context precision record pending)))
    (PaidPellScanStatePack.initial context precision record pending).stk
    (PaidPellScanStatePack.finalState context precision record pending) default default _
    (PaidPellScanStatePack.source_exec context precision record pending)
    (by intro j;rw [PaidPellScanStatePack.initial_state];cases j with
      | frame j=>cases j <;> simp [state,packCode]
      | _=>simp [state,packCode,hc,hp,hr,ht,he,PaidPellScanOriginalInput.contextSlot,
        PaidPellScanOriginalInput.precisionSlot,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j;cases j with
      | frame j=>cases j <;> simp [state,packCode,PaidPellScanStatePack.finalState,PaidPellScanStatePack.outputSlot]
      | _=>simp [state,packCode,packed,PaidPellScanStatePack.finalState,PaidPellScanStatePack.outputSlot,
        PaidPellScanOriginalInput.contextSlot,PaidPellScanOriginalInput.precisionSlot,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj;cases j with
      | front j=>cases j with
        | context=>exact (hj .context rfl).elim
        | precision=>exact (hj .precision rfl).elim
        | parse j=>cases j <;> rfl
        | _=>rfl
      | seed j=>cases j <;> first | exact (hj .record rfl).elim | rfl
      | pending=>exact (hj .reader rfl).elim
      | pack j=>cases j <;> first | exact (hj .output rfl).elim | rfl
      | _=>rfl)
  have hdefault : putIO (default : Local) default = default := rfl
  simpa only [hdefault] using e
end Execution

private theorem state_output (out : Bits) : state {empty with output:=out}=Function.update (fun _=>[]) outputSlot out := by
  funext j
  cases j with
  | front j=>cases j with
    | parse j=>cases j <;> simp [state,empty,outputSlot]
    | _=>simp [state,empty,outputSlot]
  | copy b j=>cases j <;> simp [state,empty,outputSlot]
  | den j=>cases j <;> simp [state,empty,outputSlot]
  | enumerate j=>cases j <;> simp [state,empty,outputSlot]
  | seed j=>cases j <;> simp [state,empty,outputSlot]
  | assemble j=>cases j <;> simp [state,empty,outputSlot]
  | pack j=>cases j <;> simp [state,outputSlot]
  | _=>simp [state,empty,outputSlot]

theorem source_exec {qD qE qS : ℕ}
    (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qD+1))) (E : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qE+1)))
    (S : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qS+1))) (A : MatrixCodec.Matrix) (k : ℕ)
    (qWord pending seedRecord : Bits) (denTime enumTime seedTime : ℕ)
    (hD:Runs R (natBits k) qWord denTime denTime)
    (hE:Runs E qWord pending enumTime enumTime)
    (hS:Runs S (seedWord A k) seedRecord seedTime seedTime) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) (initial A k)
      ⟨none,default,finalState (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending)⟩
      (budget A k qWord pending seedRecord denTime enumTime seedTime) := by
  let X1:=fronted A k
  let X2 : Store:={X1 with copied:=Function.update X1.copied true (natBits k).reverse}
  let X3:=denResult X2 qWord
  let X4:=enumResult X3 pending
  let X5:=pendingResult X4
  let X6 : Store:={X5 with copied:=Function.update X5.copied false (MatrixCodec.encode A).reverse}
  let X7 : Store:={X6 with copied:=Function.update X6.copied true (natBits k).reverse}
  let X8:=madeConstants X7
  let X9:=assembled X8 (seedWord A k)
  let X10:=seedResult X9 seedRecord
  let word:=PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) seedRecord pending
  let X11:=packed X10 word
  have e0:=front_call R E S A k
  have e1:=copy_call R E S X1 .den (natBits k) rfl rfl
  have e2:=den_call R E S X2 (natBits k) qWord denTime (by simp [X2]) rfl hD
  have e3:=enum_call R E S X3 qWord pending enumTime rfl rfl hE
  have e4:=pending_call R E S X4 rfl
  have e5:=copy_call R E S X5 .target (MatrixCodec.encode A) rfl
    (by simp [X5,pendingResult,X4,enumResult,X3,denResult,X2,X1,fronted,empty,copyPrecision])
  have e6:=copy_call R E S X6 .seed (natBits k) rfl
    (by simp [X6,X5,pendingResult,X4,enumResult,X3,denResult,copyPrecision])
  have e7:=constants_call R E S X7 rfl rfl
  have e8:=assemble_call R E S X8 (MatrixCodec.encode A) (natBits k)
    (by simp [X8,madeConstants,X7,X6]) (by simp [X8,madeConstants,X7]) rfl rfl rfl
  have e9:=seed_call R E S X9 (seedWord A k) seedRecord seedTime rfl rfl hS
  have e10:=pack_call R E S X10 (MatrixCodec.encode A) (natBits k) seedRecord pending rfl rfl rfl
    (by simp [X10,seedResult,X9,assembled,X8,madeConstants,X7,X6,X5,pendingResult,X4,enumResult]) rfl
  have hclean:X11={empty with output:=word.reverse}:=by
    simp only [X11,packed,X10,seedResult,X9,assembled,X8,madeConstants,X7,X6,X5,pendingResult,X4,enumResult,
      X3,denResult,X2,X1,fronted,empty]
  have hf:state X11=finalState word:=by rw [hclean,state_output];rfl
  have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .done,default,state X11⟩ ⟨none,default,state X11⟩ 1:=⟨1,rfl,le_rfl⟩
  have ee:=(((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed)
  rw [hf] at ee
  apply ee.mono
  unfold budget
  dsimp only [X4,enumResult]
  simp only [List.length_reverse]
  omega

theorem output (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanInitializer

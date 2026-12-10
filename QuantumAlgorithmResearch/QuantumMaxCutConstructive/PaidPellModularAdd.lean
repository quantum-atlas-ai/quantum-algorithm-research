import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual modular addition with preserved q/c fields. Three fixed raw
subroutines implement addition, a non-strict comparison, and natural saturated
subtraction. Only this generic source theorem has subroutine-run premises;
selecting actual subroutines is a separate resource consumer. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAdd
inductive CopyPhase where | coefficient | compareQ | compareSum | subtractQ deriving DecidableEq,Fintype
inductive CallPhase where | add | compare | subtract deriving DecidableEq,Fintype
inductive Slot where
 | front (j : PaidNaturalTripleInput.Slot) | copy (p : CopyPhase) (j : PaidWordCopy.Slot)
 | call (p : CallPhase) (j : PaidBinaryMachineCall.Slot) | pack (j : PaidIndexedScoreInputPack.Slot)
 | sum | flag | reduced
 deriving DecidableEq,Fintype
inductive Label (qD qE qS : ℕ) where
 | front (l : PaidNaturalTripleInput.Label) | copy (p : CopyPhase) (l : PaidWordCopy.Label)
 | add (l : PaidBinaryMachineCall.Label qD) | compare (l : PaidBinaryMachineCall.Label qE)
 | subtract (l : PaidBinaryMachineCall.Label qS) | branch
 | pack (subtract : Bool) (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qD qE qS : ℕ) : Inhabited (Label qD qE qS) := ⟨.front default⟩
abbrev Local := PaidNaturalTripleInput.Local × PaidBinaryMachineCall.Local
abbrev Config (qD qE qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qD qE qS) Local
abbrev rawSlot : Slot := .front PaidNaturalTripleInput.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidNaturalTripleInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def sourceSlot : CopyPhase→Slot
 | .coefficient=>.front (.field 1) | .compareSum=>.sum | _=>.front (.field 0)
def copyCode (p : CopyPhase) : PaidWordCopy.Slot→Slot | .source=>sourceSlot p | j=>.copy p j
def callCode (p : CallPhase) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>match p with
   | .add=>.front (.field 2) | .compare=>.copy .compareQ .output | .subtract=>.sum
 | .handoff .second=>match p with
   | .add=>.copy .coefficient .output | .compare=>.copy .compareSum .output | .subtract=>.copy .subtractQ .output
 | .call .output=>match p with | .add=>.sum | .compare=>.flag | .subtract=>.reduced
 | j=>.call p j
def packCode (subtract : Bool) : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front (.field 0) | .precision=>.front (.field 1)
 | .coordinates=>if subtract then .reduced else .sum | j=>.pack j
def afterCopy {qD qE qS : ℕ} : CopyPhase→Label qD qE qS
 | .coefficient=>.add default | .compareQ=>.copy .compareSum default
 | .compareSum=>.compare default | .subtractQ=>.subtract default
def callSize (qD qE qS : ℕ) : CallPhase→ℕ | .add=>qD | .compare=>qE | .subtract=>qS
def callLabel {qD qE qS : ℕ} (p : CallPhase) : PaidBinaryMachineCall.Label (callSize qD qE qS p)→Label qD qE qS :=
 match p with | .add=>Label.add | .compare=>Label.compare | .subtract=>Label.subtract
def afterCall {qD qE qS : ℕ} : CallPhase→Label qD qE qS
 | .add=>.copy .compareQ default | .compare=>.branch | .subtract=>.pack true default
def callee {qD qE qS : ℕ} (R : TM0.Machine Symbol (Fin (qD+1)))
 (E : TM0.Machine Symbol (Fin (qE+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (p : CallPhase) : TM0.Machine Symbol (Fin (callSize qD qE qS p+1)) :=
 match p with | .add=>R | .compare=>E | .subtract=>S

def program {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) : Label qD qE qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qD qE qS) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.copy .coefficient default) getFront putFront (PaidNaturalTripleInput.program l)
 | .copy p l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode p) (Label.copy p) (afterCopy p) getIO putIO (PaidWordCopy.program l)
 | .add l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .add) Label.add (.copy .compareQ default) getCall putCall (PaidBinaryMachineCall.program R l)
 | .compare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .compare) Label.compare .branch getCall putCall (PaidBinaryMachineCall.program E l)
 | .subtract l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .subtract) Label.subtract (.pack true default) getCall putCall (PaidBinaryMachineCall.program S l)
 | .branch=>.pop .flag putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.copy .subtractQ default)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.pack false default))))
 | .pack b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode b) (Label.pack b) .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 fields : Fin 3→Bits
 copied : CopyPhase→Bits
 sum : Bits
 flag : Bits
 reduced : Bits
 output : Bits
def empty : Store:=⟨[],fun _=>[],fun _=>[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>match j with | .raw=>X.raw | .field i=>X.fields i | _=>[]
 | .copy p j=>match j with | .output=>X.copied p | _=>[]
 | .call _ _=>[] | .pack j=>match j with | .output=>X.output | _=>[]
 | .sum=>X.sum | .flag=>X.flag | .reduced=>X.reduced
abbrev input := PaidNaturalTripleInput.input
def initial {qD qE qS : ℕ} (q c a : ℕ) : Config qD qE qS:=TM2.init rawSlot (input q c a).reverse
def output (q c a : ℕ) : Bits:=input q c (PellMeshAddressRecurrence.modularAdd q c a)
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def budget (q c a addTime compareTime subtractTime : ℕ) : ℕ :=
 PaidNaturalTripleInput.budget q c a+
 PaidWordCopy.budget (natBits c)+PaidWordCopy.budget (natBits q)+PaidWordCopy.budget (natBits (a+c))+
 PaidWordCopy.budget (natBits q)+
 PaidBinaryMachineCall.budget (natBits a) (natBits c) addTime+
 PaidBinaryMachineCall.budget (natBits q) (natBits (a+c)) compareTime+
 PaidBinaryMachineCall.budget (natBits (a+c)) (natBits q) subtractTime+20+
 PaidIndexedScoreInputPack.budget (natBits q) (natBits c)
  (natBits (PellMeshAddressRecurrence.modularAdd q c a)) []+1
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


private theorem copyCode_inj (p : CopyPhase) : Function.Injective (copyCode p) := by
 intro a b h;cases p <;> cases a <;> cases b <;> simp_all [copyCode,sourceSlot]
private theorem callCode_inj (p : CallPhase) : Function.Injective (callCode p) := by
 intro a b h;cases p <;> cases a with
 | handoff a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [callCode]
   | call b=>cases b <;> simp_all [callCode]
 | call a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [callCode]
   | call b=>cases b <;> simp_all [callCode]
private theorem packCode_inj (b : Bool) : Function.Injective (packCode b) := by
 intro a c h;cases b <;> cases a <;> cases c <;> simp_all [packCode]

section Execution
variable {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1)))
def fronted (q c a : ℕ) : Store :=
 {empty with fields:=fun i=>(PaidNaturalTripleInput.words q c a i).reverse}
theorem front_call (q c a : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) (initial q c a)
 ⟨some (.copy .coefficient default),default,state (fronted q c a)⟩ (PaidNaturalTripleInput.budget q c a) := by
 let X:Store:={empty with raw:=(input q c a).reverse}
 have e:=lift R E S Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.copy .coefficient default)
  getFront putFront (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidNaturalTripleInput.program (fun _=>rfl)
  (state X) (state (fronted q c a)) (PaidNaturalTripleInput.initial q c a).stk
  (PaidNaturalTripleInput.finalState q c a) default default _ (PaidNaturalTripleInput.source_exec q c a)
  (by intro j;cases j <;> simp [state,X,empty,PaidNaturalTripleInput.initial,TM2.init,PaidNaturalTripleInput.rawSlot])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | front j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qD:=qD) (qE:=qE) (qS:=qS) q c a=⟨some (.front default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | front j=>cases j <;> simp [state,X,empty,rawSlot,PaidNaturalTripleInput.rawSlot]
  | copy p j=>cases j <;> simp [state,X,empty,rawSlot]
  | pack j=>cases j <;> simp [state,X,empty,rawSlot]
  | _=>simp [state,X,empty,rawSlot]
 rw [hi]
 have hdefault : putFront (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem copy_call (X : Store) (p : CopyPhase) (word : Bits)
 (hw:state X (sourceSlot p)=word.reverse) (he:X.copied p=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.copy p default),default,state X⟩
 ⟨some (afterCopy p),default,state {X with copied:=Function.update X.copied p word.reverse}⟩
 (PaidWordCopy.budget word) := by
 have e:=lift R E S (copyCode p) (copyCode_inj p) (Label.copy p) (afterCopy p) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state X) (state {X with copied:=Function.update X.copied p word.reverse})
  (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word) default default _ (PaidWordCopy.source_exec word)
  (by intro j;cases j with
    | source=>exact hw
    | output=>simpa only [state,copyCode,PaidWordCopy.initial,PaidWordCopy.state] using he
    | _=>rfl)
  (by intro j;cases j with
    | source=>cases p <;> simpa only [copyCode,sourceSlot,state,PaidWordCopy.finalState,PaidWordCopy.state] using hw
    | _=>simp [state,copyCode,PaidWordCopy.finalState,PaidWordCopy.state])
  (by intro j hj;cases j with
    | copy z j=>cases p <;> cases z <;> cases j <;> first | exact (hj .output rfl).elim | rfl
    | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e

def called (p : CallPhase) (X : Store) (out : Bits) : Store := match p with
 | .add=>{X with fields:=Function.update X.fields 2 [],copied:=Function.update X.copied .coefficient [],sum:=out.reverse}
 | .compare=>{X with copied:=Function.update (Function.update X.copied .compareQ []) .compareSum [],flag:=out.reverse}
 | .subtract=>{X with copied:=Function.update X.copied .subtractQ [],sum:=[],reduced:=out.reverse}
theorem call_call (X : Store) (p : CallPhase) (left right out : Bits) (time space : ℕ)
 (hl:state X (callCode p (.handoff .first))=left.reverse)
 (hr:state X (callCode p (.handoff .second))=right.reverse)
 (he:state X (callCode p (.call .output))=[])
 (h:Runs (callee R E S p) (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (callLabel p default),default,state X⟩
 ⟨some (afterCall p),default,state (called p X out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 have e:=lift R E S (callCode p) (callCode_inj p) (callLabel p) (afterCall p) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program (callee R E S p))
  (by cases p <;> intro l <;> rfl)
  (state X) (state (called p X out)) (PaidBinaryMachineCall.initial (q:=callSize qD qE qS p) left right).stk
  (PaidBinaryMachineCall.finalState out) default default _ (PaidBinaryMachineCall.source_exec _ left right out time space h)
  (by intro j;cases j with
    | handoff j=>cases j with
      | first=>exact hl
      | second=>exact hr
      | _=>cases p <;> rfl
    | call j=>cases j with
      | output=>exact he
      | _=>cases p <;> rfl)
  (by intro j;cases p <;> cases j with
    | handoff j=>cases j <;> simp [state,callCode,called,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
    | call j=>cases j <;> simp [state,callCode,called,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state])
  (by intro j hj;cases j with
    | front j=>cases j with
      | field i=>cases p <;> fin_cases i <;> first | rfl | exact (hj (.handoff .first) rfl).elim
      | _=>cases p <;> rfl
    | copy z j=>cases p <;> cases z <;> cases j <;>
        first | rfl | exact (hj (.handoff .first) rfl).elim | exact (hj (.handoff .second) rfl).elim
    | sum=>cases p <;> first | rfl | exact (hj (.handoff .first) rfl).elim | exact (hj (.call .output) rfl).elim
    | flag=>cases p <;> first | rfl | exact (hj (.call .output) rfl).elim
    | reduced=>cases p <;> first | rfl | exact (hj (.call .output) rfl).elim
    | _=>cases p <;> rfl)
 have hdefault : putCall (default : Local) default = default := rfl
 simpa only [hdefault] using e

theorem branch_call (X : Store) (b : Bool) (h:X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .branch,default,state X⟩
 ⟨some (if b then .copy .subtractQ default else .pack false default),default,state {X with flag:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,getIO,putIO,h]
   all_goals refine ⟨rfl,?_⟩
   all_goals funext j
   all_goals cases j with
    | front j=>cases j <;> simp [state]
    | copy p j=>cases j <;> simp [state]
    | pack j=>cases j <;> simp [state]
    | _=>simp [state]
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,getIO,putIO,h]

def packed (b : Bool) (X : Store) (out : Bits) : Store :=
 { X with
   fields:=Function.update (Function.update X.fields 0 []) 1 []
   sum:=(if b then X.sum else [])
   reduced:=(if b then [] else X.reduced)
   output:=out.reverse }
theorem pack_call (b : Bool) (X : Store) (q c n : ℕ)
 (hq:X.fields 0=(natBits q).reverse) (hc:X.fields 1=(natBits c).reverse)
 (ha:(if b then X.reduced else X.sum)=(natBits n).reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.pack b default),default,state X⟩
 ⟨some .done,default,state (packed b X (input q c n))⟩
 (PaidIndexedScoreInputPack.budget (natBits q) (natBits c) (natBits n) []) := by
 have e:=lift R E S (packCode b) (packCode_inj b) (Label.pack b) .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed b X (input q c n)))
  (PaidIndexedScoreInputPack.initial (natBits q) (natBits c) (natBits n) []).stk
  (PaidIndexedScoreInputPack.finalState (natBits q) (natBits c) (natBits n) []) default default _
  (PaidIndexedScoreInputPack.source_exec (natBits q) (natBits c) (natBits n) [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases b <;> cases j <;> simp_all [packCode,state,PaidIndexedScoreInputPack.targetSlot,
    PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,PaidIndexedScoreInputPack.signSlot])
  (by intro j;cases b <;> cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidNaturalTripleInput.input,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
    | front j=>cases j with
      | field i=>cases b <;> fin_cases i <;>
        first | rfl | exact (hj .target rfl).elim | exact (hj .precision rfl).elim
      | _=>cases b <;> rfl
    | sum=>cases b <;> first | rfl | exact (hj .coordinates rfl).elim
    | reduced=>cases b <;> first | rfl | exact (hj .coordinates rfl).elim
    | pack j=>cases j <;> first | rfl | exact (hj .output rfl).elim
    | _=>cases b <;> rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e
end Execution

private theorem state_output (out : Bits) : state {empty with output:=out}=Function.update (fun _=>[]) outputSlot out := by
 funext j
 cases j with
 | front j=>cases j <;> simp [state,empty,outputSlot]
 | copy p j=>cases j <;> simp [state,empty,outputSlot]
 | pack j=>cases j <;> simp [state,outputSlot]
 | _=>simp [state,empty,outputSlot]

private theorem state_clean (X : Store) (word : Bits)
 (hr:X.raw=[]) (hf:∀i,X.fields i=[]) (hc:∀p,X.copied p=[])
 (hs:X.sum=[]) (hb:X.flag=[]) (hd:X.reduced=[]) (ho:X.output=word.reverse) :
 state X=finalState word := by
 funext j
 cases j with
 | front j=>cases j <;> simp [state,finalState,outputSlot,hr,hf]
 | copy p j=>cases j <;> simp [state,finalState,outputSlot,hc]
 | pack j=>cases j <;> simp [state,finalState,outputSlot,ho]
 | _=>simp [state,finalState,outputSlot,hs,hb,hd]

theorem source_exec {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (q c a addTime compareTime subtractTime : ℕ)
 (hAdd:Runs R (natBits a++natBits c) (natBits (a+c)) addTime addTime)
 (hCompare:Runs E (natBits q++natBits (a+c)) [decide (q ≤ a+c)] compareTime compareTime)
 (hSubtract:Runs S (natBits (a+c)++natBits q) (natBits (a+c-q)) subtractTime subtractTime) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) (initial q c a)
 ⟨none,default,finalState (output q c a)⟩ (budget q c a addTime compareTime subtractTime) := by
 let X0:=fronted q c a
 let X1:Store:={X0 with copied:=Function.update X0.copied .coefficient (natBits c).reverse}
 let X2:=called .add X1 (natBits (a+c))
 let X3:Store:={X2 with copied:=Function.update X2.copied .compareQ (natBits q).reverse}
 let X4:Store:={X3 with copied:=Function.update X3.copied .compareSum (natBits (a+c)).reverse}
 let X5:=called .compare X4 [decide (q ≤ a+c)]
 let X6:Store:={X5 with flag:=[]}
 have e0:=front_call R E S q c a
 have e1:=copy_call R E S X0 .coefficient (natBits c) rfl rfl
 have e2:=call_call R E S X1 .add (natBits a) (natBits c) (natBits (a+c)) addTime addTime
  rfl (by simp [X1,state,callCode]) rfl hAdd
 have e3:=copy_call R E S X2 .compareQ (natBits q) rfl (by simp [X2,called,X1,X0,fronted,empty])
 have e4:=copy_call R E S X3 .compareSum (natBits (a+c)) rfl (by simp [X3,X2,called,X1,X0,fronted,empty])
 have e5:=call_call R E S X4 .compare (natBits q) (natBits (a+c)) [decide (q ≤ a+c)] compareTime compareTime
  (by simp [X4,X3,state,callCode]) (by simp [X4,state,callCode]) rfl hCompare
 have e6:=branch_call R E S X5 (decide (q ≤ a+c)) rfl
 by_cases hq:q ≤ a+c
 · have eb:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .branch,default,state X5⟩
     ⟨some (.copy .subtractQ default),default,state X6⟩ 20 := by simpa only [hq,decide_true,ite_true] using e6
   let X7:Store:={X6 with copied:=Function.update X6.copied .subtractQ (natBits q).reverse}
   let X8:=called .subtract X7 (natBits (a+c-q))
   let word:=input q c (a+c-q)
   let X9:=packed true X8 word
   have e7:=copy_call R E S X6 .subtractQ (natBits q) rfl
    (by simp [X6,X5,called,X4,X3,X2,X1,X0,fronted,empty])
   have e8:=call_call R E S X7 .subtract (natBits (a+c)) (natBits q) (natBits (a+c-q)) subtractTime subtractTime
    rfl (by simp [X7,state,callCode]) rfl hSubtract
   have e9:=pack_call R E S true X8 q c (a+c-q) rfl rfl rfl rfl
   have hclean:state X9=finalState word := by
    apply state_clean
    · rfl
    · intro i;fin_cases i <;> simp [X9,packed,X8,called,X7,X6,X5,X4,X3,X2,X1,X0,fronted,PaidNaturalTripleInput.words]
    · intro p;cases p <;> simp [X9,packed,X8,called,X7,X6,X5,X4,X3,X2,X1,X0,fronted,empty]
    · rfl
    · rfl
    · rfl
    · rfl
   have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .done,default,state X9⟩ ⟨none,default,state X9⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans eb).trans e7).trans e8).trans e9).trans ed)
   rw [hclean] at ee
   have hout:word=output q c a:=by simp only [word,output,PellMeshAddressRecurrence.modularAdd,if_pos hq]
   rw [hout] at ee
   apply ee.mono
   unfold budget
   rw [PellMeshAddressRecurrence.modularAdd,if_pos hq]
   omega
 · have eb:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .branch,default,state X5⟩
     ⟨some (.pack false default),default,state X6⟩ 20 := by simpa only [hq,decide_false,Bool.false_eq_true,ite_false] using e6
   let word:=input q c (a+c)
   let X7:=packed false X6 word
   have e7:=pack_call R E S false X6 q c (a+c) rfl rfl rfl rfl
   have hclean:state X7=finalState word := by
    apply state_clean
    · rfl
    · intro i;fin_cases i <;> simp [X7,packed,X6,X5,called,X4,X3,X2,X1,X0,fronted,PaidNaturalTripleInput.words]
    · intro p;cases p <;> simp [X7,packed,X6,X5,called,X4,X3,X2,X1,X0,fronted,empty]
    · rfl
    · rfl
    · rfl
    · rfl
   have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .done,default,state X7⟩ ⟨none,default,state X7⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans eb).trans e7).trans ed)
   rw [hclean] at ee
   have hout:word=output q c a:=by simp only [word,output,PellMeshAddressRecurrence.modularAdd,if_neg hq]
   rw [hout] at ee
   apply ee.mono
   unfold budget
   rw [PellMeshAddressRecurrence.modularAdd,if_neg hq]
   omega

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse := by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAdd

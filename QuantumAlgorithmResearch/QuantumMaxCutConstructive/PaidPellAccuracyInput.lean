import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physically prepare matrix/precision input from matrix/reciprocal accuracy.
The original matrix is preserved by parsing and actual bank reassembly, while
one fixed scalar machine computes the original first-crossing precision. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAccuracyInput
inductive Slot where
 | front (j : PaidPellScanOriginalInput.Slot) | call (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot) | index
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | front (l : PaidPellScanOriginalInput.Label) | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.front default⟩
abbrev Local := PaidPellScanOriginalInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qM) Local
abbrev rawSlot : Slot := .front PaidPellScanOriginalInput.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellScanOriginalInput.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w)
def callCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>.front .precision | .output=>.index | j=>.call j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front .context | .precision=>.index | j=>.pack j
def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qM) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.call default) getFront putFront (PaidPellScanOriginalInput.program l)
 | .call l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.pack default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 context : Bits
 precision : Bits
 index : Bits
 output : Bits
def empty : Store:=⟨[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>match j with
   | .parse .raw=>X.raw | .context=>X.context | .precision=>X.precision | _=>[]
 | .call _=>[]
 | .pack j=>match j with | .output=>X.output | _=>[]
 | .index=>X.index
def input (A : MatrixCodec.Matrix) (N : ℕ) := MatrixCodec.encode A++natBits N
def output (A : MatrixCodec.Matrix) (N : ℕ) := MatrixCodec.encode A++natBits (PaidReciprocalPellIndex.index N)
def initial {qM : ℕ} (A : MatrixCodec.Matrix) (N : ℕ) : Config qM:=TM2.init rawSlot (input A N).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def budget (A : MatrixCodec.Matrix) (N time : ℕ) := PaidPellScanOriginalInput.budget A N+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length time+
 PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits (PaidReciprocalPellIndex.index N)) [] []+1
private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qM : ℕ}
    (Mraw : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qM) (ret : Label qM) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program Mraw (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program Mraw) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program Mraw) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem callCode_inj : Function.Injective callCode := by
 intro a b h;cases a <;> cases b <;> simp_all [callCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
section Execution
variable {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
def fronted (A : MatrixCodec.Matrix) (N : ℕ) : Store:=
 {empty with context:=(MatrixCodec.encode A).reverse,precision:=(natBits N).reverse}
theorem front_call (A : MatrixCodec.Matrix) (N : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial A N) ⟨some (.call default),default,state (fronted A N)⟩
 (PaidPellScanOriginalInput.budget A N) := by
 let X:Store:={empty with raw:=(input A N).reverse}
 have e:=lift M Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.call default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellScanOriginalInput.program (fun _=>rfl)
  (state X) (state (fronted A N)) (PaidPellScanOriginalInput.initial A N).stk
  (PaidPellScanOriginalInput.finalState A N) default default _ (PaidPellScanOriginalInput.source_exec A N)
  (by intro j;cases j with
   | parse j=>cases j <;> simp [state,X,PaidPellScanOriginalInput.initial,TM2.init,PaidPellScanOriginalInput.rawSlot,input,PaidPellScanOriginalInput.input]
   | _=>simp [state,X,empty,PaidPellScanOriginalInput.initial,TM2.init,PaidPellScanOriginalInput.rawSlot])
  (by intro j;cases j with | parse j=>cases j <;> rfl | _=>rfl)
  (by intro j hj;cases j with | front j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qM:=qM) A N=⟨some (.front default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j;cases j with
  | front j=>cases j with
    | parse j=>cases j <;> simp [state,X,rawSlot,PaidPellScanOriginalInput.rawSlot]
    | _=>simp [state,X,empty,rawSlot,PaidPellScanOriginalInput.rawSlot]
  | call j=>cases j <;> simp [state,rawSlot]
  | pack j=>cases j <;> simp [state,X,empty,rawSlot]
  | _=>simp [state,X,empty,rawSlot]
 rw [hi]
 have hdefault : putFront (default : Local) default = default := rfl
 simpa only [hdefault] using e

def called (X : Store) (word : Bits) : Store:={X with precision:=[],index:=word.reverse}
theorem call_call (X : Store) (N : ℕ) (word : Bits) (time : ℕ)
 (hi:X.precision=(natBits N).reverse) (he:X.index=[])
 (h:Runs M (natBits N) word time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call default),default,state X⟩
  ⟨some (.pack default),default,state (called X word)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length time) := by
 have e:=lift M callCode callCode_inj Label.call (.pack default) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  (state X) (state (called X word)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=qM) (natBits N)).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot word.reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ h)
  (by intro j;cases j with | raw=>exact hi | output=>exact he | _=>rfl)
  (by intro j;cases j <;> simp [callCode,state,called,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j with
   | front j=>cases j with
     | precision=>exact (hj .raw rfl).elim
     | parse j=>cases j <;> rfl
     | _=>rfl
   | index=>exact (hj .output rfl).elim
   | _=>rfl)
 have hdefault : putCall (default : Local) default = default := rfl
 simpa only [hdefault] using e

def packed (X : Store) (word : Bits) : Store:={X with context:=[],index:=[],output:=word.reverse}
theorem pack_call (X : Store) (Aword kword : Bits)
 (hA:X.context=Aword.reverse) (hK:X.index=kword.reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack default),default,state X⟩
  ⟨some .done,default,state (packed X (Aword++kword))⟩
  (PaidIndexedScoreInputPack.budget Aword kword [] []) := by
 have e:=lift M packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed X (Aword++kword))) (PaidIndexedScoreInputPack.initial Aword kword [] []).stk
  (PaidIndexedScoreInputPack.finalState Aword kword [] []) default default _ (PaidIndexedScoreInputPack.source_exec Aword kword [] [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;> simp [packCode,state,hA,hK,he,
   PaidIndexedScoreInputPack.targetSlot,PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,PaidIndexedScoreInputPack.signSlot])
  (by intro j;cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
   | front j=>cases j with
     | context=>exact (hj .target rfl).elim
     | parse j=>cases j <;> rfl
     | _=>rfl
   | index=>exact (hj .precision rfl).elim
   | pack j=>cases j <;> first | exact (hj .output rfl).elim | rfl
   | _=>rfl)
 have hdefault : putIO (default : Local) default = default := rfl
 simpa only [hdefault] using e
end Execution

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (A : MatrixCodec.Matrix) (N time : ℕ)
 (h:Runs M (natBits N) (natBits (PaidReciprocalPellIndex.index N)) time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial A N) ⟨none,default,finalState (output A N)⟩ (budget A N time) := by
 let X0:=fronted A N
 let X1:=called X0 (natBits (PaidReciprocalPellIndex.index N))
 let X2:=packed X1 (output A N)
 have e0:=front_call M A N
 have e1:=call_call M X0 N (natBits (PaidReciprocalPellIndex.index N)) time rfl rfl h
 have e2:=pack_call M X1 (MatrixCodec.encode A) (natBits (PaidReciprocalPellIndex.index N)) rfl rfl rfl
 have hf:state X2=finalState (output A N):=by
  funext j;cases j with
  | front j=>cases j with | parse j=>cases j <;> simp [state,X2,packed,X1,called,X0,fronted,empty,finalState,outputSlot] | _=>simp [state,X2,packed,X1,called,X0,fronted,empty,finalState,outputSlot]
  | call j=>cases j <;> simp [state,finalState,outputSlot]
  | pack j=>cases j <;> simp [state,X2,packed,finalState,outputSlot]
  | _=>simp [state,X2,packed,finalState,outputSlot]
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state X2⟩ ⟨none,default,state X2⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((e0.trans e1).trans e2).trans ed)
 rw [hf] at ee
 exact ee

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAccuracyInput

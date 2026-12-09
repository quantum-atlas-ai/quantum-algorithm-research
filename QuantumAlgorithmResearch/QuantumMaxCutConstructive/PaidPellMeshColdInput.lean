import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physically prepare the original cold Pell mesh address from just k and r.
Only the generic source has the three fixed child-machine contracts. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshColdInput
inductive Phase where | coefficient | prepare | loop deriving DecidableEq,Fintype
inductive Slot where
 | front (j : PaidPellPrecisionParity.Slot) | call (p : Phase) (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot) | coefficient | prepared | loop | output
 deriving DecidableEq,Fintype
inductive Label (qC qF qL : ℕ) where
 | front (l : PaidPellPrecisionParity.Label) | discard
 | coefficient (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qC) | pack (l : PaidIndexedScoreInputPack.Label)
 | prepare (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qF) | loop (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qL) | done
 deriving DecidableEq,Fintype
instance (qC qF qL : ℕ) : Inhabited (Label qC qF qL) := ⟨.front default⟩
abbrev Local := PaidPellPrecisionParity.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qC qF qL : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qC qF qL) Local
abbrev rawSlot : Slot := .front PaidPellPrecisionParity.rawSlot
abbrev outputSlot : Slot := .output
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w)
def inputSlot : Phase→Slot | .coefficient=>.front .precision | .prepare=>.prepared | .loop=>.loop
def resultSlot : Phase→Slot | .coefficient=>.coefficient | .prepare=>.loop | .loop=>.output
def callCode (p : Phase) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>inputSlot p | .output=>resultSlot p | j=>.call p j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front .tail | .precision=>.coefficient | .output=>.prepared | j=>.pack j
def callSize (qC qF qL : ℕ) : Phase→ℕ | .coefficient=>qC | .prepare=>qF | .loop=>qL
def callLabel {qC qF qL : ℕ} (p : Phase) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label (callSize qC qF qL p)→Label qC qF qL :=
 match p with | .coefficient=>Label.coefficient | .prepare=>Label.prepare | .loop=>Label.loop
def afterCall {qC qF qL : ℕ} : Phase→Label qC qF qL
 | .coefficient=>.pack default | .prepare=>.loop default | .loop=>.done
def callee {qC qF qL : ℕ} (R : TM0.Machine Symbol (Fin (qC+1)))
 (E : TM0.Machine Symbol (Fin (qF+1))) (S : TM0.Machine Symbol (Fin (qL+1)))
 (p : Phase) : TM0.Machine Symbol (Fin (callSize qC qF qL p+1)) :=
 match p with | .coefficient=>R | .prepare=>E | .loop=>S
def program {qC qF qL : ℕ} (R : TM0.Machine Symbol (Fin (qC+1)))
 (E : TM0.Machine Symbol (Fin (qF+1))) (S : TM0.Machine Symbol (Fin (qL+1))) :
 Label qC qF qL→TM2.Stmt (fun _ : Slot=>Bool) (Label qC qF qL) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front .discard getFront putFront (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.front .parity) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.coefficient default)))
 | .coefficient l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .coefficient) Label.coefficient (.pack default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.prepare default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .prepare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .prepare) Label.prepare (.loop default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program E l)
 | .loop l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode .loop) Label.loop .done getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 precision : Bits
 parity : Bits
 index : Bits
 coefficient : Bits
 prepared : Bits
 loop : Bits
 output : Bits
def empty : Store:=⟨[],[],[],[],[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .front j=>match j with | .raw=>X.raw | .precision=>X.precision | .parity=>X.parity | .tail=>X.index | _=>[]
 | .call _ _=>[] | .pack _=>[] | .coefficient=>X.coefficient | .prepared=>X.prepared | .loop=>X.loop | .output=>X.output
def input (k r : ℕ) := natBits k++natBits r
def coefficientWord (k : ℕ) := natBits (PellGateParameters.denominator k)++natBits (PellMeshAddressRecurrence.coefficient k)
def prepWord (k r : ℕ) := natBits r++coefficientWord k
def loopWord (k r : ℕ) := natBits r++framed (natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0))
def output (k r : ℕ) := natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++natBits (PellGateParameters.meshIndex k r))
def initial {qC qF qL : ℕ} (k r : ℕ) : Config qC qF qL:=TM2.init rawSlot (input k r).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def budget (k r tC tF tL : ℕ) := PaidPellPrecisionParity.budget k (natBits r)+20+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tC+
 PaidIndexedScoreInputPack.budget (natBits r) (coefficientWord k) [] []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (prepWord k r).length tF+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (loopWord k r).length tL+1
private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qC qF qL : ℕ}
    (R : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qC+1))) (E : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qF+1)))
    (S : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qL+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qC qF qL) (ret : Label qC qF qL) (get : Local→σ) (put : Local→σ→Local)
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


private theorem callCode_inj (p : Phase) : Function.Injective (callCode p) := by
 intro a b h;cases p <;> cases a <;> cases b <;> simp_all [callCode,inputSlot,resultSlot]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
section Execution
variable {qC qF qL : ℕ}
 (R : TM0.Machine Symbol (Fin (qC+1))) (E : TM0.Machine Symbol (Fin (qF+1))) (S : TM0.Machine Symbol (Fin (qL+1)))
def fronted (k r : ℕ) : Store:={empty with precision:=(natBits k).reverse,parity:=[decide (Even k)],index:=(natBits r).reverse}
theorem front_call (k r : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) (initial k r) ⟨some .discard,default,state (fronted k r)⟩
 (PaidPellPrecisionParity.budget k (natBits r)) := by
 let X:Store:={empty with raw:=(input k r).reverse}
 have e:=lift R E S Slot.front (fun _ _ h=>Slot.front.inj h) Label.front .discard
  getFront putFront (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  (state X) (state (fronted k r)) (PaidPellPrecisionParity.initial k (natBits r)).stk
  (PaidPellPrecisionParity.finalState k (natBits r)) default default _ (PaidPellPrecisionParity.source_exec k (natBits r))
  (by intro j;cases j <;> simp [state,X,empty,PaidPellPrecisionParity.initial,TM2.init,PaidPellPrecisionParity.rawSlot,input,PaidPellPrecisionParity.input])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | front j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qC:=qC) (qF:=qF) (qL:=qL) k r=⟨some (.front default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j;cases j with
  | front j=>cases j <;> simp [state,X,empty,rawSlot,PaidPellPrecisionParity.rawSlot]
  | _=>simp [state,X,empty,rawSlot]
 rw [hi]
 have hput : putFront (default : Local) default = default := rfl
 simpa only [hput] using e

theorem discard_call (X : Store) (b : Bool) (h:X.parity=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some .discard,default,state X⟩
  ⟨some (.coefficient default),default,state {X with parity:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h]
   constructor
   · rfl
   · funext j;cases j with | front j=>cases j <;> simp [state] | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h]

def called (p : Phase) (X : Store) (out : Bits) : Store:=match p with
 | .coefficient=>{X with precision:=[],coefficient:=out.reverse}
 | .prepare=>{X with prepared:=[],loop:=out.reverse}
 | .loop=>{X with loop:=[],output:=out.reverse}
theorem call_call (X : Store) (p : Phase) (word out : Bits) (time : ℕ)
 (hi:state X (inputSlot p)=word.reverse) (he:state X (resultSlot p)=[])
 (h:Runs (callee R E S p) word out time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (callLabel p default),default,state X⟩
  ⟨some (afterCall p),default,state (called p X out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 have e:=lift R E S (callCode p) (callCode_inj p) (callLabel p) (afterCall p) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program (callee R E S p))
  (by cases p <;> intro l <;> rfl)
  (state X) (state (called p X out)) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=callSize qC qF qL p) word).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot out.reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec _ word out time time h)
  (by intro j;cases j with
   | raw=>exact hi
   | output=>exact he
   | _=>rfl)
  (by intro j;cases p <;> cases j <;> simp [callCode,inputSlot,resultSlot,state,called,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j with
   | front j=>cases p <;> cases j <;> first | exact (hj .raw rfl).elim | rfl
   | coefficient=>cases p <;> first | exact (hj .output rfl).elim | rfl
   | prepared=>cases p <;> first | exact (hj .raw rfl).elim | rfl
   | loop=>cases p <;> first | exact (hj .raw rfl).elim | exact (hj .output rfl).elim | rfl
   | output=>cases p <;> first | exact (hj .output rfl).elim | rfl
   | _=>cases p <;> rfl)
 have hput : putCall (default : Local) default = default := rfl
 simpa only [hput] using e

def packed (X : Store) (out : Bits) : Store:={X with index:=[],coefficient:=[],prepared:=out.reverse}
theorem pack_call (X : Store) (rword cword : Bits)
 (hr:X.index=rword.reverse) (hc:X.coefficient=cword.reverse) (he:X.prepared=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program R E S) ⟨some (.pack default),default,state X⟩
  ⟨some (.prepare default),default,state (packed X (rword++cword))⟩
  (PaidIndexedScoreInputPack.budget rword cword [] []) := by
 have e:=lift R E S packCode packCode_inj Label.pack (.prepare default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed X (rword++cword))) (PaidIndexedScoreInputPack.initial rword cword [] []).stk
  (PaidIndexedScoreInputPack.finalState rword cword [] []) default default _
  (PaidIndexedScoreInputPack.source_exec rword cword [] [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;> simp [packCode,state,hr,hc,he,
   PaidIndexedScoreInputPack.targetSlot,PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,PaidIndexedScoreInputPack.signSlot])
  (by intro j;cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,
   PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
   | front j=>cases j <;> first | exact (hj .target rfl).elim | rfl
   | coefficient=>exact (hj .precision rfl).elim
   | prepared=>exact (hj .output rfl).elim
   | _=>rfl)
 have hput : putIO (default : Local) default = default := rfl
 simpa only [hput] using e
end Execution

theorem source_exec {qC qF qL : ℕ}
 (C : TM0.Machine Symbol (Fin (qC+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (L : TM0.Machine Symbol (Fin (qL+1))) (k r tC tF tL : ℕ)
 (hC:Runs C (natBits k) (coefficientWord k) tC tC)
 (hF:Runs F (prepWord k r) (loopWord k r) tF tF)
 (hL:Runs L (loopWord k r) (output k r) tL tL) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C F L) (initial k r)
  ⟨none,default,finalState (output k r)⟩ (budget k r tC tF tL) := by
 let X0:=fronted k r
 let X1:Store:={X0 with parity:=[]}
 let X2:=called .coefficient X1 (coefficientWord k)
 let X3:=packed X2 (prepWord k r)
 let X4:=called .prepare X3 (loopWord k r)
 let X5:=called .loop X4 (output k r)
 have e0:=front_call C F L k r
 have e1:=discard_call C F L X0 (decide (Even k)) rfl
 have e2:=call_call C F L X1 .coefficient (natBits k) (coefficientWord k) tC rfl rfl hC
 have e3:=pack_call C F L X2 (natBits r) (coefficientWord k) rfl rfl rfl
 have e4:=call_call C F L X3 .prepare (prepWord k r) (loopWord k r) tF rfl rfl hF
 have e5:=call_call C F L X4 .loop (loopWord k r) (output k r) tL rfl rfl hL
 have hf:state X5=finalState (output k r):=by
  funext j;cases j with
  | front j=>cases j <;> simp [state,X5,called,X4,X3,packed,X2,X1,X0,fronted,empty,finalState,outputSlot]
  | _=>simp [state,X5,called,X4,X3,packed,X2,X1,X0,fronted,empty,finalState,outputSlot]
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C F L) ⟨some .done,default,state X5⟩ ⟨none,default,state X5⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans ed)
 rw [hf] at ee
 exact ee

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshColdInput

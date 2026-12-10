import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Three paid calls to the same address machine, starting from just the four
original fields. Physical output order is Z(t), Y(s), Z(r). -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellThreeAddresses
inductive Slot where
 | parity (j : PaidPellPrecisionParity.Slot) | front (j : PaidNaturalTripleInput.Slot)
 | copy (i : Fin 3) (j : PaidWordCopy.Slot) | call (i : Fin 3) (j : PaidBinaryMachineCall.Slot)
 | pack (j : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | parity (l : PaidPellPrecisionParity.Label) | discard | front (l : PaidNaturalTripleInput.Label)
 | copy (i : Fin 3) (l : PaidWordCopy.Label) | call (i : Fin 3) (l : PaidBinaryMachineCall.Label qM)
 | drain (l : Fin 1) | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.parity default⟩
abbrev Local := PaidPellPrecisionParity.Local × PaidNaturalTripleInput.Local × PaidBinaryMachineCall.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qM) Local
abbrev rawSlot : Slot := .parity PaidPellPrecisionParity.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
def getParity (v : Local) := v.1
def putParity (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getFront (v : Local) := v.2.1
def putFront (v : Local) (w : PaidNaturalTripleInput.Local) : Local := (v.1,w,v.2.2)
def getCall (v : Local) := v.2.2
def putCall (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,w)
def getIO (v : Local) := v.2.2.1
def putIO (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol) : Local := (v.1,v.2.1,w,v.2.2.2)
def coordinate : Fin 3→Fin 3 | 0=>2 | 1=>1 | _=>0
def frontCode : PaidNaturalTripleInput.Slot→Slot | .raw=>.parity .tail | j=>.front j
def copyCode (i : Fin 3) : PaidWordCopy.Slot→Slot | .source=>.parity .precision | j=>.copy i j
def callCode (i : Fin 3) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.copy i .output | .handoff .second=>.front (.field (coordinate i)) | j=>.call i j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.call 0 PaidBinaryMachineCall.outputSlot | .precision=>.call 1 PaidBinaryMachineCall.outputSlot | .coordinates=>.call 2 PaidBinaryMachineCall.outputSlot | j=>.pack j
def afterCall {qM : ℕ} (i : Fin 3) : Label qM :=
 if h:i.val+1<3 then .copy ⟨i.val+1,h⟩ default else .drain 0
def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qM) Local
 | .parity l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.parity Label.parity .discard getParity putParity (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.parity .parity) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.front default)))
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.copy 0 default) getFront putFront (PaidNaturalTripleInput.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (.call i default) getIO putIO (PaidWordCopy.program l)
 | .call i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (callCode i) (Label.call i) (afterCall i) getCall putCall (PaidBinaryMachineCall.program M l)
 | .drain l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>Slot.parity .precision) Label.drain (.pack default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 precision : Bits
 flag : Bits
 remaining : Bits
 fields : Fin 3→Bits
 copies : Fin 3→Bits
 addresses : Fin 3→Bits
 output : Bits
def empty : Store:=⟨[],[],[],[],fun _=>[],fun _=>[],fun _=>[],[]⟩
def state (X : Store) : Slot→Bits
 | .parity j=>match j with | .raw=>X.raw | .precision=>X.precision | .parity=>X.flag | .tail=>X.remaining | _=>[]
 | .front j=>match j with | .field i=>X.fields i | _=>[]
 | .copy i j=>match j with | .output=>X.copies i | _=>[]
 | .call i j=>match j with | .call .output=>X.addresses i | _=>[]
 | .pack j=>match j with | .output=>X.output | _=>[]
def rest (r s t : ℕ) := PaidNaturalTripleInput.input r s t
def input (k r s t : ℕ) := natBits k++rest r s t
def address (k x : ℕ) := natBits (PellGateParameters.meshIndex k x)
def output (k r s t : ℕ) := address k t++(address k s++address k r)
def initial {qM : ℕ} (k r s t : ℕ) : Config qM:=TM2.init rawSlot (input k r s t).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def drainFee (bits : Bits) := bits.length^2+3*bits.length+3
def budget (k r s t tR tS tT : ℕ) := PaidPellPrecisionParity.budget k (rest r s t)+20+
 PaidNaturalTripleInput.budget r s t+3*PaidWordCopy.budget (natBits k)+
 PaidBinaryMachineCall.budget (natBits k) (natBits r) tR+
 PaidBinaryMachineCall.budget (natBits k) (natBits s) tS+
 PaidBinaryMachineCall.budget (natBits k) (natBits t) tT+drainFee (natBits k)+
 PaidIndexedScoreInputPack.budget (address k t) (address k s) (address k r) []+1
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


private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> simp_all [frontCode]
private theorem copyCode_inj (i : Fin 3) : Function.Injective (copyCode i) := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode]
private theorem callCode_inj (i : Fin 3) : Function.Injective (callCode i) := by
 intro a b h;cases a with
 | handoff a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [callCode]
   | call b=>cases b <;> simp_all [callCode]
 | call a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [callCode]
   | call b=>cases b <;> simp_all [callCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]
section Execution
variable {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
def parsed (k r s t : ℕ) : Store:={empty with precision:=(natBits k).reverse,flag:=[decide (Even k)],remaining:=(rest r s t).reverse}
theorem parity_call (k r s t : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial k r s t) ⟨some .discard,default,state (parsed k r s t)⟩
 (PaidPellPrecisionParity.budget k (rest r s t)) := by
 let X:Store:={empty with raw:=(input k r s t).reverse}
 have e:=lift M Slot.parity (fun _ _ h=>Slot.parity.inj h) Label.parity .discard getParity putParity
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  (state X) (state (parsed k r s t)) (PaidPellPrecisionParity.initial k (rest r s t)).stk
  (PaidPellPrecisionParity.finalState k (rest r s t)) default default _ (PaidPellPrecisionParity.source_exec k (rest r s t))
  (by intro j;cases j <;> simp [state,X,empty,input,PaidPellPrecisionParity.initial,TM2.init,PaidPellPrecisionParity.rawSlot,PaidPellPrecisionParity.input])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | parity j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qM:=qM) k r s t=⟨some (.parity default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j;cases j with
  | parity j=>cases j <;> simp [state,X,empty,rawSlot,PaidPellPrecisionParity.rawSlot]
  | front j=>cases j <;> simp [state,X,empty,rawSlot]
  | copy i j=>cases j <;> simp [state,X,empty,rawSlot]
  | call i j=>cases j with | handoff j=>cases j <;> simp [state,rawSlot] | call j=>cases j <;> simp [state,X,empty,rawSlot]
  | pack j=>cases j <;> simp [state,X,empty,rawSlot]
 rw [hi]
 simpa only [show putParity (default : Local) default = default by rfl] using e

theorem discard_call (X : Store) (b : Bool) (h:X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .discard,default,state X⟩
  ⟨some (.front default),default,state {X with flag:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h]
   constructor
   · rfl
   · funext j;cases j with | parity j=>cases j <;> simp [state] | _=>rfl
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h]

def fronted (X : Store) (r s t : ℕ) : Store:={X with remaining:=[],fields:=fun i=>(PaidNaturalTripleInput.words r s t i).reverse}
theorem front_call (X : Store) (r s t : ℕ) (hw:X.remaining=(rest r s t).reverse) (he:∀i,X.fields i=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.front default),default,state X⟩
  ⟨some (.copy 0 default),default,state (fronted X r s t)⟩ (PaidNaturalTripleInput.budget r s t) := by
 have e:=lift M frontCode frontCode_inj Label.front (.copy 0 default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidNaturalTripleInput.program (fun _=>rfl)
  (state X) (state (fronted X r s t)) (PaidNaturalTripleInput.initial r s t).stk
  (PaidNaturalTripleInput.finalState r s t) default default _ (PaidNaturalTripleInput.source_exec r s t)
  (by intro j;cases j <;> simp [frontCode,state,PaidNaturalTripleInput.initial,TM2.init,PaidNaturalTripleInput.rawSlot,hw,he,rest])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with
   | parity j=>cases j <;> first | exact (hj .raw rfl).elim | rfl
   | front j=>cases j with | field i=>exact (hj (.field i) rfl).elim | _=>rfl
   | _=>rfl)
 simpa only [show putFront (default : Local) default = default by rfl] using e

theorem copy_call (X : Store) (i : Fin 3) (k : ℕ) (hw:X.precision=(natBits k).reverse) (he:X.copies i=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.copy i default),default,state X⟩
  ⟨some (.call i default),default,state {X with copies:=Function.update X.copies i (natBits k).reverse}⟩
  (PaidWordCopy.budget (natBits k)) := by
 have e:=lift M (copyCode i) (copyCode_inj i) (Label.copy i) (.call i default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state X) (state {X with copies:=Function.update X.copies i (natBits k).reverse})
  (PaidWordCopy.initial (natBits k)).stk (PaidWordCopy.finalState (natBits k)) default default _ (PaidWordCopy.source_exec (natBits k))
  (by intro j;cases j <;> simp [state,copyCode,PaidWordCopy.initial,PaidWordCopy.state,hw,he])
  (by intro j;cases j <;> simp [state,copyCode,PaidWordCopy.finalState,PaidWordCopy.state,hw])
  (by intro j hj;cases j with
   | copy z j=>by_cases hz:z=i
               · subst z;cases j <;> first | exact (hj .output rfl).elim | rfl
               · cases j <;> simp [state,Function.update_of_ne hz]
   | _=>rfl)
 simpa only [show putIO (default : Local) default = default by rfl] using e

def called (X : Store) (i : Fin 3) (out : Bits) : Store:=
 {X with fields:=Function.update X.fields (coordinate i) [],copies:=Function.update X.copies i [],addresses:=Function.update X.addresses i out.reverse}
theorem call_call (X : Store) (i : Fin 3) (k x : ℕ) (time : ℕ)
 (hk:X.copies i=(natBits k).reverse) (hx:X.fields (coordinate i)=(natBits x).reverse) (he:X.addresses i=[])
 (h:Runs M (natBits k++natBits x) (address k x) time time) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.call i default),default,state X⟩
  ⟨some (afterCall i),default,state (called X i (address k x))⟩ (PaidBinaryMachineCall.budget (natBits k) (natBits x) time) := by
 have hout : ∀ j : Slot,(∀ l,callCode i l≠j)→state (called X i (address k x)) j=state X j := by
  intro j hj
  cases j with
  | front j=>
    cases j with
    | field z=>
      by_cases hz:z=coordinate i
      · subst z;exact (hj (.handoff .second) rfl).elim
      · simp [state,called,Function.update_of_ne hz]
    | _=>rfl
  | copy z j=>
    by_cases hz:z=i
    · subst z;cases j <;> first | exact (hj (.handoff .first) rfl).elim | rfl
    · cases j <;> simp [state,called,Function.update_of_ne hz]
  | call z j=>
    by_cases hz:z=i
    · subst z
      cases j with
      | handoff j=>cases j <;> rfl
      | call j=>cases j <;> first | exact (hj (.call .output) rfl).elim | rfl
    · cases j with
      | handoff j=>cases j <;> rfl
      | call j=>cases j <;> simp [state,called,Function.update_of_ne hz]
  | _=>rfl
 have e:=lift M (callCode i) (callCode_inj i) (Label.call i) (afterCall i) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program M) (fun _=>rfl)
  (state X) (state (called X i (address k x))) (PaidBinaryMachineCall.initial (q:=qM) (natBits k) (natBits x)).stk
  (PaidBinaryMachineCall.finalState (address k x)) default default _ (PaidBinaryMachineCall.source_exec M (natBits k) (natBits x) (address k x) time time h)
  (by intro j;cases j with
   | handoff j=>cases j <;> simp [callCode,state,PaidBinaryMachineCall.initial,PaidBinaryMachineCall.state,hk,hx]
   | call j=>cases j <;> simp [callCode,state,PaidBinaryMachineCall.initial,PaidBinaryMachineCall.state,he])
  (by intro j;cases j with
   | handoff j=>cases j <;> simp [callCode,state,called,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call j=>cases j <;> simp [callCode,state,called,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state])
  hout
 simpa only [show putCall (default : Local) default = default by rfl] using e

theorem drain_call (X : Store) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.drain 0),default,state X⟩
  ⟨some (.pack default),default,state {X with precision:=[]}⟩ (drainFee X.precision) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run X.precision (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock X.precision (default : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol)
 have e:=lift M (fun _ : Fin 1=>Slot.parity .precision) (fun _ _ _=>Subsingleton.elim _ _)
  Label.drain (.pack default) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) (state X) (state {X with precision:=[]})
  (fun _=>X.precision) (fun _=>[]) 0 none _ ⟨X.precision.length+1,hr,hc.le⟩
  (by intro j;fin_cases j;rfl) (by intro j;fin_cases j;rfl)
  (by intro j hj;cases j with
   | parity j=>cases j <;> first | exact (hj 0 rfl).elim | rfl
   | _=>rfl)
 simpa only [show putIO (default : Local) none = default by rfl,drainFee] using e

def packed (X : Store) (word : Bits) : Store:={X with addresses:=fun _=>[],output:=word.reverse}
theorem pack_call (X : Store) (T S R : Bits)
 (hT:X.addresses 0=T.reverse) (hS:X.addresses 1=S.reverse) (hR:X.addresses 2=R.reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack default),default,state X⟩
  ⟨some .done,default,state (packed X (T++(S++R)))⟩ (PaidIndexedScoreInputPack.budget T S R []) := by
 have e:=lift M packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed X (T++(S++R)))) (PaidIndexedScoreInputPack.initial T S R []).stk
  (PaidIndexedScoreInputPack.finalState T S R []) default default _ (PaidIndexedScoreInputPack.source_exec T S R [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;> simp [packCode,state,hT,hS,hR,he,
   PaidIndexedScoreInputPack.targetSlot,PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,
   PaidIndexedScoreInputPack.signSlot,PaidBinaryMachineCall.outputSlot])
  (by intro j;cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,
   PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,PaidBinaryMachineCall.outputSlot])
  (by intro j hj;cases j with
   | call i j=>fin_cases i <;> cases j with
     | handoff j=>cases j <;> rfl
     | call j=>cases j <;> first | exact (hj .target rfl).elim | exact (hj .precision rfl).elim | exact (hj .coordinates rfl).elim | rfl
   | pack j=>cases j <;> first | exact (hj .output rfl).elim | rfl
   | _=>rfl)
 simpa only [show putIO (default : Local) default = default by rfl] using e
end Execution

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (k r s t tR tS tT : ℕ)
 (hR:Runs M (natBits k++natBits r) (address k r) tR tR)
 (hS:Runs M (natBits k++natBits s) (address k s) tS tS)
 (hT:Runs M (natBits k++natBits t) (address k t) tT tT) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial k r s t)
  ⟨none,default,finalState (output k r s t)⟩ (budget k r s t tR tS tT) := by
 let X0:=parsed k r s t
 let X1:Store:={X0 with flag:=[]}
 let X2:=fronted X1 r s t
 let X3:Store:={X2 with copies:=Function.update X2.copies 0 (natBits k).reverse}
 let X4:=called X3 0 (address k t)
 let X5:Store:={X4 with copies:=Function.update X4.copies 1 (natBits k).reverse}
 let X6:=called X5 1 (address k s)
 let X7:Store:={X6 with copies:=Function.update X6.copies 2 (natBits k).reverse}
 let X8:=called X7 2 (address k r)
 let X9:Store:={X8 with precision:=[]}
 let X10:=packed X9 (output k r s t)
 have e0:=parity_call M k r s t
 have e1:=discard_call M X0 (decide (Even k)) rfl
 have e2:=front_call M X1 r s t rfl (fun _=>rfl)
 have e3:=copy_call M X2 0 k rfl rfl
 have e4:=call_call M X3 0 k t tT (by simp [X3]) rfl rfl hT
 have e5:=copy_call M X4 1 k rfl (by simp [X4,called,X3,X2,fronted,X1,X0,parsed,empty])
 have e6:=call_call M X5 1 k s tS (by simp [X5]) rfl (by simp [X5,X4,called,X3,X2,fronted,X1,X0,parsed,empty]) hS
 have e7:=copy_call M X6 2 k rfl (by simp [X6,called,X5,X4,X3,X2,fronted,X1,X0,parsed,empty])
 have e8:=call_call M X7 2 k r tR (by simp [X7]) rfl (by simp [X7,X6,called,X5,X4,X3,X2,fronted,X1,X0,parsed,empty]) hR
 have e9:=drain_call M X8
 have e10:=pack_call M X9 (address k t) (address k s) (address k r)
  (by simp [X9,X8,called,X7,X6,X5,X4]) (by simp [X9,X8,called,X7,X6]) (by simp [X9,X8,called]) rfl
 have hf:state X10=finalState (output k r s t):=by
  funext j;cases j with
  | parity j=>cases j <;> simp [state,X10,packed,X9,X8,called,X7,X6,X5,X4,X3,X2,fronted,X1,X0,parsed,empty,finalState,outputSlot]
  | front j=>cases j with
    | field i=>fin_cases i <;> simp [state,X10,packed,X9,X8,called,X7,X6,X5,X4,X3,X2,fronted,X1,X0,parsed,empty,finalState,outputSlot,coordinate]
    | _=>simp [state,finalState,outputSlot]
  | copy i j=>cases j <;> fin_cases i <;> simp [state,X10,packed,X9,X8,called,X7,X6,X5,X4,X3,X2,fronted,X1,X0,parsed,empty,finalState,outputSlot]
  | call i j=>cases j with | handoff j=>cases j <;> simp [state,finalState,outputSlot] | call j=>cases j <;> simp [state,X10,packed,finalState,outputSlot]
  | pack j=>cases j <;> simp [state,X10,packed,finalState,outputSlot]
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state X10⟩ ⟨none,default,state X10⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 simp only [X8,called,X7,X6,X5,X4,X3,X2,fronted,X1,X0,parsed,drainFee,List.length_reverse]
 omega

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse:=by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellThreeAddresses

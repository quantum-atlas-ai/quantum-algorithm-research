import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshAddressRecurrence
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Produce the original natural Pell mesh coefficient from sole k.
Parity is read physically, the actual pair is copied and projected, and the
actual even flag chooses paid additions/subtractions. Only the generic source
has child Runs premises; choosing actual children belongs to its consumer. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshCoefficient
inductive RawPhase where | pair | first | second deriving DecidableEq,Fintype
inductive BinaryPhase where | add | even | odd deriving DecidableEq,Fintype
inductive Slot where
 | parity (j : PaidPellPrecisionParity.Slot) | pairCopy (j : PaidWordCopy.Slot)
 | rawCall (p : RawPhase) (j : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | qCopy (i : Fin 3) (j : PaidWordCopy.Slot)
 | binary (p : BinaryPhase) (j : PaidBinaryMachineCall.Slot) | pack (j : PaidIndexedScoreInputPack.Slot)
 | pair | numerator | denominator | twice | coefficient
 deriving DecidableEq,Fintype
inductive Label (qP qF qQ qA qS : ℕ) where
 | parity (l : PaidPellPrecisionParity.Label) | pair (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qP)
 | pairCopy (l : PaidWordCopy.Label) | first (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qF) | second (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qQ)
 | branch | qCopy (i : Fin 3) (l : PaidWordCopy.Label) | add (l : PaidBinaryMachineCall.Label qA)
 | even (l : PaidBinaryMachineCall.Label qS) | odd (l : PaidBinaryMachineCall.Label qS)
 | pack (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qP qF qQ qA qS : ℕ) : Inhabited (Label qP qF qQ qA qS) := ⟨.parity default⟩
abbrev Local := PaidPellPrecisionParity.Local × PaidBinaryMachineCall.Local
abbrev Config (qP qF qQ qA qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qP qF qQ qA qS) Local
abbrev rawSlot : Slot := .parity PaidPellPrecisionParity.rawSlot
abbrev outputSlot : Slot := .pack PaidIndexedScoreInputPack.outputSlot
def getParity (v : Local) := v.1
def putParity (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getRaw (v : Local) := v.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def getBinary (v : Local) := v.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,w)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def rawCode (p : RawPhase) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>match p with | .pair=>.parity .precision | .first=>.pair | .second=>.pairCopy .output
 | .output=>match p with | .pair=>.pair | .first=>.numerator | .second=>.denominator
 | j=>.rawCall p j
def pairCopyCode : PaidWordCopy.Slot→Slot | .source=>.pair | j=>.pairCopy j
def qCopyCode (i : Fin 3) : PaidWordCopy.Slot→Slot | .source=>.denominator | j=>.qCopy i j
def binaryCode (p : BinaryPhase) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>match p with | .add=>.qCopy 0 .output | .even=>.twice | .odd=>.numerator
 | .handoff .second=>match p with | .add=>.qCopy 1 .output | .even=>.numerator | .odd=>.qCopy 2 .output
 | .call .output=>match p with | .add=>.twice | _=>.coefficient
 | j=>.binary p j
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.denominator | .precision=>.coefficient | j=>.pack j
def rawSize (qP qF qQ : ℕ) : RawPhase→ℕ | .pair=>qP | .first=>qF | .second=>qQ
def rawLabel {qP qF qQ qA qS : ℕ} (p : RawPhase) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label (rawSize qP qF qQ p)→Label qP qF qQ qA qS :=
 match p with | .pair=>Label.pair | .first=>Label.first | .second=>Label.second
def afterRaw {qP qF qQ qA qS : ℕ} : RawPhase→Label qP qF qQ qA qS
 | .pair=>.pairCopy default | .first=>.second default | .second=>.branch
def rawMachine {qP qF qQ : ℕ} (P : TM0.Machine Symbol (Fin (qP+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) (Q : TM0.Machine Symbol (Fin (qQ+1))) (p : RawPhase) :
 TM0.Machine Symbol (Fin (rawSize qP qF qQ p+1)) := match p with | .pair=>P | .first=>F | .second=>Q
def binarySize (qA qS : ℕ) : BinaryPhase→ℕ | .add=>qA | _=>qS
def binaryLabel {qP qF qQ qA qS : ℕ} (p : BinaryPhase) : PaidBinaryMachineCall.Label (binarySize qA qS p)→Label qP qF qQ qA qS :=
 match p with | .add=>Label.add | .even=>Label.even | .odd=>Label.odd
def afterBinary {qP qF qQ qA qS : ℕ} : BinaryPhase→Label qP qF qQ qA qS | .add=>.even default | _=>.pack default
def binaryMachine {qA qS : ℕ} (A : TM0.Machine Symbol (Fin (qA+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (p : BinaryPhase) : TM0.Machine Symbol (Fin (binarySize qA qS p+1)) := match p with | .add=>A | .even=>S | .odd=>S
def afterCopy {qP qF qQ qA qS : ℕ} (i : Fin 3) : Label qP qF qQ qA qS :=
 if i=0 then .qCopy 1 default else if i=1 then .add default else .odd default

def program {qP qF qQ qA qS : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) : Label qP qF qQ qA qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qP qF qQ qA qS) Local
 | .parity l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.parity Label.parity (.pair default) getParity putParity (PaidPellPrecisionParity.program l)
 | .pair l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .pair) Label.pair (.pairCopy default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P l)
 | .pairCopy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt pairCopyCode Label.pairCopy (.first default) getIO putIO (PaidWordCopy.program l)
 | .first l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .first) Label.first (.second default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program F l)
 | .second l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .second) Label.second .branch getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program Q l)
 | .branch=>.pop (.parity .parity) putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.qCopy 0 default)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.qCopy 2 default))))
 | .qCopy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (qCopyCode i) (Label.qCopy i) (afterCopy i) getIO putIO (PaidWordCopy.program l)
 | .add l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode .add) Label.add (.even default) getBinary putBinary (PaidBinaryMachineCall.program A l)
 | .even l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode .even) Label.even (.pack default) getBinary putBinary (PaidBinaryMachineCall.program S l)
 | .odd l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode .odd) Label.odd (.pack default) getBinary putBinary (PaidBinaryMachineCall.program S l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 raw : Bits
 precision : Bits
 flag : Bits
 pair : Bits
 pairCopy : Bits
 numerator : Bits
 denominator : Bits
 copies : Fin 3→Bits
 twice : Bits
 coefficient : Bits
 output : Bits
def empty : Store:=⟨[],[],[],[],[],[],[],fun _=>[],[],[],[]⟩
def state (X : Store) : Slot→Bits
 | .parity j=>match j with | .raw=>X.raw | .precision=>X.precision | .parity=>X.flag | _=>[]
 | .pairCopy j=>match j with | .output=>X.pairCopy | _=>[]
 | .qCopy i j=>match j with | .output=>X.copies i | _=>[]
 | .rawCall _ _=>[] | .binary _ _=>[] | .pack j=>match j with | .output=>X.output | _=>[]
 | .pair=>X.pair | .numerator=>X.numerator | .denominator=>X.denominator | .twice=>X.twice | .coefficient=>X.coefficient
def input (k : ℕ) : Bits:=natBits k
def pairWord (k : ℕ) : Bits:=natBits (PellGateParameters.numerator k)++natBits (PellGateParameters.denominator k)
def output (k : ℕ) : Bits:=natBits (PellGateParameters.denominator k)++natBits (PellMeshAddressRecurrence.coefficient k)
def initial {qP qF qQ qA qS : ℕ} (k : ℕ) : Config qP qF qQ qA qS:=TM2.init rawSlot (input k).reverse
def finalState (word : Bits) : Slot→Bits:=Function.update (fun _=>[]) outputSlot word.reverse
def budget (k tP tF tQ tA tSE tSO : ℕ) : ℕ :=
 let p:=PellGateParameters.numerator k
 let q:=PellGateParameters.denominator k
 PaidPellPrecisionParity.budget k []+PaidWordCopy.budget (pairWord k)+3*PaidWordCopy.budget (natBits q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tP+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tF+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tQ+
 PaidBinaryMachineCall.budget (natBits q) (natBits q) tA+
 PaidBinaryMachineCall.budget (natBits (2*q)) (natBits p) tSE+
 PaidBinaryMachineCall.budget (natBits p) (natBits q) tSO+20+
 PaidIndexedScoreInputPack.budget (natBits q) (natBits (PellMeshAddressRecurrence.coefficient k)) [] []+1
private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
  classical
  funext j
  by_cases h:∃ k,code k=j
  · obtain ⟨k,rfl⟩:=h;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm
private theorem lift {qP qF qQ qA qS : ℕ}
    (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
    (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
    (S : TM0.Machine Symbol (Fin (qS+1)))
    {K Λ σ : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
    (labels : Λ→Label qP qF qQ qA qS) (ret : Label qP qF qQ qA qS) (get : Local→σ) (put : Local→σ→Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program P F Q A S (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (X Y : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,a⟩ ⟨none,last,b⟩ B)
    (hX : ∀ k,X (code k)=a k) (hY : ∀ k,Y (code k)=b k)
    (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (labels l),default,X⟩ ⟨some ret,put default last,Y⟩ B := by
  obtain ⟨ticks,hr,hc⟩:=e
  obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
    (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
    (fun data k bit=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bit)
    hg hp M (program P F Q A S) hcode default ticks _ _ hr
  have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X a hinj hX
  have hf:=frame_eq code hinj X Y b hY ho
  refine ⟨ticks,?_,?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc



private theorem rawCode_inj (p : RawPhase) : Function.Injective (rawCode p) := by
 intro a b h;cases p <;> cases a <;> cases b <;> simp_all [rawCode]
private theorem pairCopyCode_inj : Function.Injective pairCopyCode := by
 intro a b h;cases a <;> cases b <;> simp_all [pairCopyCode]
private theorem qCopyCode_inj (i : Fin 3) : Function.Injective (qCopyCode i) := by
 intro a b h;cases a <;> cases b <;> simp_all [qCopyCode]
private theorem binaryCode_inj (p : BinaryPhase) : Function.Injective (binaryCode p) := by
 intro a b h;cases p <;> cases a with
 | handoff a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [binaryCode]
   | call b=>cases b <;> simp_all [binaryCode]
 | call a=>cases a <;> cases b with
   | handoff b=>cases b <;> simp_all [binaryCode]
   | call b=>cases b <;> simp_all [binaryCode]
private theorem packCode_inj : Function.Injective packCode := by
 intro a b h;cases a <;> cases b <;> simp_all [packCode]

section Execution
variable {qP qF qQ qA qS : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (S : TM0.Machine Symbol (Fin (qS+1)))
def parsed (k : ℕ) : Store := {empty with precision:=(natBits k).reverse,flag:=[decide (Even k)]}
theorem parity_call (k : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) (initial k)
 ⟨some (.pair default),default,state (parsed k)⟩ (PaidPellPrecisionParity.budget k []) := by
 let X:Store:={empty with raw:=(natBits k).reverse}
 have e:=lift P F Q A S Slot.parity (fun _ _ h=>Slot.parity.inj h) Label.parity (.pair default)
  getParity putParity (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  (state X) (state (parsed k)) (PaidPellPrecisionParity.initial k []).stk (PaidPellPrecisionParity.finalState k [])
  default default _ (PaidPellPrecisionParity.source_exec k [])
  (by intro j;cases j <;> simp [state,X,empty,PaidPellPrecisionParity.initial,TM2.init,PaidPellPrecisionParity.rawSlot,PaidPellPrecisionParity.input])
  (by intro j;cases j <;> rfl)
  (by intro j hj;cases j with | parity j=>exact (hj j rfl).elim | _=>rfl)
 have hi:initial (qP:=qP) (qF:=qF) (qQ:=qQ) (qA:=qA) (qS:=qS) k=⟨some (.parity default),default,state X⟩:=by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | parity j=>cases j <;> simp [state,X,empty,rawSlot,input,PaidPellPrecisionParity.rawSlot]
  | pairCopy j=>cases j <;> simp [state,X,empty,rawSlot]
  | qCopy i j=>cases j <;> simp [state,X,empty,rawSlot]
  | pack j=>cases j <;> simp [state,X,empty,rawSlot]
  | _=>simp [state,X,empty,rawSlot]
 rw [hi]
 simpa only [show putParity (default : Local) default = default by rfl] using e

def rawResult (p : RawPhase) (X : Store) (out : Bits) : Store:=match p with
 | .pair=>{X with precision:=[],pair:=out.reverse}
 | .first=>{X with pair:=[],numerator:=out.reverse}
 | .second=>{X with pairCopy:=[],denominator:=out.reverse}
theorem raw_call (X : Store) (p : RawPhase) (word out : Bits) (time space : ℕ)
 (hw:state X (rawCode p .raw)=word.reverse) (he:state X (rawCode p .output)=[])
 (h:Runs (rawMachine P F Q p) word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (rawLabel p default),default,state X⟩
 ⟨some (afterRaw p),default,state (rawResult p X out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 have e:=lift P F Q A S (rawCode p) (rawCode_inj p) (rawLabel p) (afterRaw p) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program (rawMachine P F Q p))
  (by cases p <;> intro l <;> rfl)
  (state X) (state (rawResult p X out))
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q:=rawSize qP qF qQ p) word).stk
  (Function.update (fun _=>[]) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot out.reverse) default default _
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec _ word out time space h)
  (by intro j;cases j with | raw=>exact hw | output=>exact he | _=>cases p <;> rfl)
  (by intro j;cases p <;> cases j <;> simp [state,rawCode,rawResult,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
  (by intro j hj;cases j with
    | parity j=>cases p <;> cases j <;> first | rfl | exact (hj .raw rfl).elim
    | pairCopy j=>cases p <;> cases j <;> first | rfl | exact (hj .raw rfl).elim
    | pair=>cases p <;> first | rfl | exact (hj .raw rfl).elim | exact (hj .output rfl).elim
    | numerator=>cases p <;> first | rfl | exact (hj .output rfl).elim
    | denominator=>cases p <;> first | rfl | exact (hj .output rfl).elim
    | _=>cases p <;> rfl)
 simpa only [show putRaw (default : Local) default = default by rfl] using e

theorem pair_copy_call (X : Store) (word : Bits) (hw:X.pair=word.reverse) (he:X.pairCopy=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (.pairCopy default),default,state X⟩
 ⟨some (.first default),default,state {X with pairCopy:=word.reverse}⟩ (PaidWordCopy.budget word) := by
 have e:=lift P F Q A S pairCopyCode pairCopyCode_inj Label.pairCopy (.first default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state X) (state {X with pairCopy:=word.reverse}) (PaidWordCopy.initial word).stk (PaidWordCopy.finalState word)
  default default _ (PaidWordCopy.source_exec word)
  (by intro j;cases j <;> simp [state,pairCopyCode,PaidWordCopy.initial,PaidWordCopy.state,hw,he])
  (by intro j;cases j <;> simp [state,pairCopyCode,PaidWordCopy.finalState,PaidWordCopy.state,hw])
  (by intro j hj;cases j with
    | pairCopy j=>cases j <;> first | rfl | exact (hj .output rfl).elim
    | _=>rfl)
 simpa only [show putIO (default : Local) default = default by rfl] using e

theorem q_copy_call (X : Store) (i : Fin 3) (q : ℕ) (hw:X.denominator=(natBits q).reverse) (he:X.copies i=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (.qCopy i default),default,state X⟩
 ⟨some (afterCopy i),default,state {X with copies:=Function.update X.copies i (natBits q).reverse}⟩ (PaidWordCopy.budget (natBits q)) := by
 have e:=lift P F Q A S (qCopyCode i) (qCopyCode_inj i) (Label.qCopy i) (afterCopy i) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  (state X) (state {X with copies:=Function.update X.copies i (natBits q).reverse})
  (PaidWordCopy.initial (natBits q)).stk (PaidWordCopy.finalState (natBits q))
  default default _ (PaidWordCopy.source_exec (natBits q))
  (by intro j;cases j <;> simp [state,qCopyCode,PaidWordCopy.initial,PaidWordCopy.state,hw,he])
  (by intro j;cases j <;> simp [state,qCopyCode,PaidWordCopy.finalState,PaidWordCopy.state,hw])
  (by intro j hj;cases j with
    | qCopy z j=>fin_cases i <;> fin_cases z <;> cases j <;> first | rfl | exact (hj .output rfl).elim
    | _=>rfl)
 simpa only [show putIO (default : Local) default = default by rfl] using e

def binaryResult (p : BinaryPhase) (X : Store) (out : Bits) : Store:=match p with
 | .add=>{X with copies:=Function.update (Function.update X.copies 0 []) 1 [],twice:=out.reverse}
 | .even=>{X with twice:=[],numerator:=[],coefficient:=out.reverse}
 | .odd=>{X with numerator:=[],copies:=Function.update X.copies 2 [],coefficient:=out.reverse}
theorem binary_call (X : Store) (p : BinaryPhase) (left right out : Bits) (time space : ℕ)
 (hl:state X (binaryCode p (.handoff .first))=left.reverse)
 (hr:state X (binaryCode p (.handoff .second))=right.reverse)
 (he:state X (binaryCode p (.call .output))=[])
 (h:Runs (binaryMachine A S p) (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (binaryLabel p default),default,state X⟩
 ⟨some (afterBinary p),default,state (binaryResult p X out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 have e:=lift P F Q A S (binaryCode p) (binaryCode_inj p) (binaryLabel p) (afterBinary p) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program (binaryMachine A S p))
  (by cases p <;> intro l <;> rfl)
  (state X) (state (binaryResult p X out)) (PaidBinaryMachineCall.initial (q:=binarySize qA qS p) left right).stk
  (PaidBinaryMachineCall.finalState out) default default _ (PaidBinaryMachineCall.source_exec _ left right out time space h)
  (by intro j;cases j with
    | handoff j=>cases j with | first=>exact hl | second=>exact hr | _=>cases p <;> rfl
    | call j=>cases j with | output=>exact he | _=>cases p <;> rfl)
  (by intro j;cases p <;> cases j with
    | handoff j=>cases j <;> simp [state,binaryCode,binaryResult,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
    | call j=>cases j <;> simp [state,binaryCode,binaryResult,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state])
  (by intro j hj;cases j with
    | qCopy i j=>cases p <;> fin_cases i <;> cases j <;> first | rfl | exact (hj (.handoff .first) rfl).elim | exact (hj (.handoff .second) rfl).elim
    | numerator=>cases p <;> first | rfl | exact (hj (.handoff .first) rfl).elim | exact (hj (.handoff .second) rfl).elim
    | twice=>cases p <;> first | rfl | exact (hj (.handoff .first) rfl).elim | exact (hj (.call .output) rfl).elim
    | coefficient=>cases p <;> first | rfl | exact (hj (.call .output) rfl).elim
    | _=>cases p <;> rfl)
 simpa only [show putBinary (default : Local) default = default by rfl] using e

theorem branch_call (X : Store) (b : Bool) (h:X.flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some .branch,default,state X⟩
 ⟨some (if b then .qCopy 0 default else .qCopy 2 default),default,state {X with flag:=[]}⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,getIO,putIO,h]
   all_goals refine ⟨rfl,?_⟩
   all_goals funext j
   all_goals cases j with
    | parity j=>cases j <;> simp [state]
    | pairCopy j=>cases j <;> simp [state]
    | qCopy i j=>cases j <;> simp [state]
    | pack j=>cases j <;> simp [state]
    | _=>simp [state]
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,getIO,putIO,h]

def packed (X : Store) (word : Bits) : Store:={X with denominator:=[],coefficient:=[],output:=word.reverse}
theorem pack_call (X : Store) (q c : ℕ) (hq:X.denominator=(natBits q).reverse)
 (hc:X.coefficient=(natBits c).reverse) (he:X.output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some (.pack default),default,state X⟩
 ⟨some .done,default,state (packed X (natBits q++natBits c))⟩
 (PaidIndexedScoreInputPack.budget (natBits q) (natBits c) [] []) := by
 have e:=lift P F Q A S packCode packCode_inj Label.pack .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  (state X) (state (packed X (natBits q++natBits c)))
  (PaidIndexedScoreInputPack.initial (natBits q) (natBits c) [] []).stk
  (PaidIndexedScoreInputPack.finalState (natBits q) (natBits c) [] []) default default _
  (PaidIndexedScoreInputPack.source_exec (natBits q) (natBits c) [] [])
  (by intro j;rw [PaidIndexedScoreInputPack.initial_state];cases j <;> simp_all [packCode,state,PaidIndexedScoreInputPack.targetSlot,
    PaidIndexedScoreInputPack.precisionSlot,PaidIndexedScoreInputPack.coordinatesSlot,PaidIndexedScoreInputPack.signSlot])
  (by intro j;cases j <;> simp [packCode,state,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord])
  (by intro j hj;cases j with
    | denominator=>exact (hj .target rfl).elim
    | coefficient=>exact (hj .precision rfl).elim
    | pack j=>cases j <;> first | rfl | exact (hj .output rfl).elim
    | _=>rfl)
 simpa only [show putIO (default : Local) default = default by rfl] using e
end Execution

private theorem state_clean (X : Store) (word : Bits)
 (hr:X.raw=[]) (hk:X.precision=[]) (hb:X.flag=[]) (hp:X.pair=[]) (hpc:X.pairCopy=[])
 (hnum:X.numerator=[]) (hden:X.denominator=[]) (hc:∀i,X.copies i=[])
 (ht:X.twice=[]) (hco:X.coefficient=[]) (ho:X.output=word.reverse) : state X=finalState word := by
 funext j
 cases j with
 | parity j=>cases j <;> simp [state,finalState,outputSlot,hr,hk,hb]
 | pairCopy j=>cases j <;> simp [state,finalState,outputSlot,hpc]
 | qCopy i j=>cases j <;> simp [state,finalState,outputSlot,hc]
 | pack j=>cases j <;> simp [state,finalState,outputSlot,ho]
 | _=>simp [state,finalState,outputSlot,hp,hnum,hden,ht,hco]

theorem source_exec {qP qF qQ qA qS : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (Q : TM0.Machine Symbol (Fin (qQ+1))) (A : TM0.Machine Symbol (Fin (qA+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (k tP tF tQ tA tSE tSO : ℕ)
 (hP:Runs P (natBits k) (pairWord k) tP tP)
 (hF:Runs F (pairWord k) (natBits (PellGateParameters.numerator k)) tF tF)
 (hQ:Runs Q (pairWord k) (natBits (PellGateParameters.denominator k)) tQ tQ)
 (hA:Runs A (natBits (PellGateParameters.denominator k)++natBits (PellGateParameters.denominator k))
  (natBits (2*PellGateParameters.denominator k)) tA tA)
 (hSE:Runs S (natBits (2*PellGateParameters.denominator k)++natBits (PellGateParameters.numerator k))
  (natBits (2*PellGateParameters.denominator k-PellGateParameters.numerator k)) tSE tSE)
 (hSO:Runs S (natBits (PellGateParameters.numerator k)++natBits (PellGateParameters.denominator k))
  (natBits (PellGateParameters.numerator k-PellGateParameters.denominator k)) tSO tSO) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) (initial k) ⟨none,default,finalState (output k)⟩ (budget k tP tF tQ tA tSE tSO) := by
 let p:=PellGateParameters.numerator k
 let q:=PellGateParameters.denominator k
 let X0:=parsed k
 let X1:=rawResult .pair X0 (pairWord k)
 let X2:Store:={X1 with pairCopy:=(pairWord k).reverse}
 let X3:=rawResult .first X2 (natBits p)
 let X4:=rawResult .second X3 (natBits q)
 let X5:Store:={X4 with flag:=[]}
 have e0:=parity_call P F Q A S k
 have e1:=raw_call P F Q A S X0 .pair (natBits k) (pairWord k) tP tP rfl rfl hP
 have e2:=pair_copy_call P F Q A S X1 (pairWord k) rfl rfl
 have e3:=raw_call P F Q A S X2 .first (pairWord k) (natBits p) tF tF rfl rfl hF
 have e4:=raw_call P F Q A S X3 .second (pairWord k) (natBits q) tQ tQ rfl rfl hQ
 have e5:=branch_call P F Q A S X4 (decide (Even k)) rfl
 by_cases hk:Even k
 · have eb:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some .branch,default,state X4⟩
    ⟨some (.qCopy 0 default),default,state X5⟩ 20:=by simpa only [hk,decide_true,ite_true] using e5
   let X6:Store:={X5 with copies:=Function.update X5.copies 0 (natBits q).reverse}
   let X7:Store:={X6 with copies:=Function.update X6.copies 1 (natBits q).reverse}
   let X8:=binaryResult .add X7 (natBits (2*q))
   let X9:=binaryResult .even X8 (natBits (2*q-p))
   let word:=natBits q++natBits (2*q-p)
   let X10:=packed X9 word
   have e6:=q_copy_call P F Q A S X5 0 q rfl rfl
   have e7:=q_copy_call P F Q A S X6 1 q rfl (by simp [X6,X5,X4,rawResult,X3,X2,X1,X0,parsed,empty])
   have e8:=binary_call P F Q A S X7 .add (natBits q) (natBits q) (natBits (2*q)) tA tA
    (by simp [X7,X6,state,binaryCode]) (by simp [X7,state,binaryCode]) rfl hA
   have e9:=binary_call P F Q A S X8 .even (natBits (2*q)) (natBits p) (natBits (2*q-p)) tSE tSE rfl rfl rfl hSE
   have e10:=pack_call P F Q A S X9 q (2*q-p) rfl rfl rfl
   have hclean:state X10=finalState word:=by
    apply state_clean
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i;fin_cases i <;> simp [X10,packed,X9,binaryResult,X8,X7,X6,X5,X4,rawResult,X3,X2,X1,X0,parsed,empty]
    · rfl
    · rfl
    · rfl
   have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some .done,default,state X10⟩ ⟨none,default,state X10⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=(((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans eb).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed)
   rw [hclean] at ee
   have hout:word=output k:=by simp only [word,output,PellMeshAddressRecurrence.coefficient,if_pos hk,p,q]
   rw [hout] at ee
   apply ee.mono
   unfold budget
   dsimp only
   rw [PellMeshAddressRecurrence.coefficient,if_pos hk]
   change _ ≤ PaidPellPrecisionParity.budget k []+PaidWordCopy.budget (pairWord k)+3*PaidWordCopy.budget (natBits q)+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tP+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tF+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tQ+PaidBinaryMachineCall.budget (natBits q) (natBits q) tA+
    PaidBinaryMachineCall.budget (natBits (2*q)) (natBits p) tSE+PaidBinaryMachineCall.budget (natBits p) (natBits q) tSO+20+
    PaidIndexedScoreInputPack.budget (natBits q) (natBits (2*q-p)) [] []+1
   omega
 · have eb:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some .branch,default,state X4⟩
    ⟨some (.qCopy 2 default),default,state X5⟩ 20:=by
     simpa only [hk,decide_false,Bool.false_eq_true,ite_false] using e5
   let X6:Store:={X5 with copies:=Function.update X5.copies 2 (natBits q).reverse}
   let X7:=binaryResult .odd X6 (natBits (p-q))
   let word:=natBits q++natBits (p-q)
   let X8:=packed X7 word
   have e6:=q_copy_call P F Q A S X5 2 q rfl rfl
   have e7:=binary_call P F Q A S X6 .odd (natBits p) (natBits q) (natBits (p-q)) tSO tSO
    rfl (by simp [X6,state,binaryCode]) rfl hSO
   have e8:=pack_call P F Q A S X7 q (p-q) rfl rfl rfl
   have hclean:state X8=finalState word:=by
    apply state_clean
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i;fin_cases i <;> simp [X8,packed,X7,binaryResult,X6,X5,X4,rawResult,X3,X2,X1,X0,parsed,empty]
    · rfl
    · rfl
    · rfl
   have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P F Q A S) ⟨some .done,default,state X8⟩ ⟨none,default,state X8⟩ 1:=⟨1,rfl,le_rfl⟩
   have ee:=(((((((((e0.trans e1).trans e2).trans e3).trans e4).trans eb).trans e6).trans e7).trans e8).trans ed)
   rw [hclean] at ee
   have hout:word=output k:=by simp only [word,output,PellMeshAddressRecurrence.coefficient,if_neg hk,p,q]
   rw [hout] at ee
   apply ee.mono
   unfold budget
   dsimp only
   rw [PellMeshAddressRecurrence.coefficient,if_neg hk]
   change _ ≤ PaidPellPrecisionParity.budget k []+PaidWordCopy.budget (pairWord k)+3*PaidWordCopy.budget (natBits q)+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tP+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tF+
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (pairWord k).length tQ+PaidBinaryMachineCall.budget (natBits q) (natBits q) tA+
    PaidBinaryMachineCall.budget (natBits (2*q)) (natBits p) tSE+PaidBinaryMachineCall.budget (natBits p) (natBits q) tSO+20+
    PaidIndexedScoreInputPack.budget (natBits q) (natBits (p-q)) [] []+1
   omega

theorem output_slot (word : Bits) : finalState word outputSlot=word.reverse := by simp [finalState]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshCoefficient

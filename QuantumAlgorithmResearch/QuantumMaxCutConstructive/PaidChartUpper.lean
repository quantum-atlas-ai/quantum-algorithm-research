import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The actual chart upper endpoint from the sole thirteen natural fields.
The two unused coordinates are drained; the third feeds absolute value,
one-plus-absolute-value and multiplication by a paid literal two. A second
literal two is written after the first is consumed, before scaled bisection. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidChartUpper
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DirectionChartData
inductive Bank where
 | raw | count | coordinate (i : Fin 3) | absolute | one | sum | two | square | scale | scaled | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | front (k : PaidCountVectorInput.Slot) | raw (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | binary (k : PaidBinaryMachineCall.Slot) | pack (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (qA qD qP qS : ℕ) where
 | front (l : PaidCountVectorInput.Label) | drain (b : Bool) (l : Fin 1)
 | absolute (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qA) | literal (i : Fin 3)
 | addition (l : PaidBinaryMachineCall.Label qD) | product (l : PaidBinaryMachineCall.Label qP)
 | pack (l : PaidIndexedScoreInputPack.Label) | scaled (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS) | done
 deriving DecidableEq,Fintype
instance (qA qD qP qS : ℕ) : Inhabited (Label qA qD qP qS) := ⟨.front default⟩
abbrev Local := PaidCountVectorInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qA qD qP qS : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qA qD qP qS) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := DirectionChartData.input
abbrev output := DirectionChartData.chartOutput

def state (S : Store) : Slot→Bits | .bank b=>S b | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidCountVectorInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getBinary (v : Local) := v.2.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def frontCode : PaidCountVectorInput.Slot→Slot
 | .front .raw=>.bank .raw | .front .precision=>.bank .count
 | .vector (.coordinate i)=>.bank (.coordinate i) | k=>.front k
def drainBank (b : Bool) : Bank := .coordinate (if b then 1 else 0)
def unaryCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.raw k
def leftBank (b : Bool) : Bank := if b then .two else .one
def rightBank (b : Bool) : Bank := if b then .sum else .absolute
def resultBank (b : Bool) : Bank := if b then .square else .sum
def binaryCode (b : Bool) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank (leftBank b) | .handoff .second=>.bank (rightBank b)
 | .call .output=>.bank (resultBank b) | k=>.binary k
def literalBank : Fin 3→Bank | 0=>.one | 1=>.two | _=>.scale
def literalWord (i : Fin 3) : Bits := RedundantGridTable.encode (ofNat (if i=0 then 1 else 2))
def literalNext {qA qD qP qS : ℕ} : Fin 3→Label qA qD qP qS
 | 0=>.addition default | 1=>.product default | _=>.pack default
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .count | .precision=>.bank .square | .coordinates=>.bank .scale
 | .output=>.bank .scaled | k=>.pack k

def program {qA qD qP qS : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (P : TM0.Machine Symbol (Fin (qP+1))) (S : TM0.Machine Symbol (Fin (qS+1))) :
 Label qA qD qP qS→TM2.Stmt (fun _ : Slot=>Bool) (Label qA qD qP qS) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.drain false 0) getFront putFront (PaidCountVectorInput.program l)
 | .drain b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.bank (drainBank b)) (Label.drain b)
    (if b then .absolute default else .drain true 0) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .absolute l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode (.coordinate 2) .absolute) Label.absolute (.literal 0) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A l)
 | .literal i=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank (literalBank i)) (literalWord i) (.goto (fun _=>literalNext i))
 | .addition l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode false) Label.addition (.literal 1) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .product l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode true) Label.product (.literal 2) getBinary putBinary (PaidBinaryMachineCall.program P l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.scaled default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .scaled l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode .scaled .output) Label.scaled .done getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .done=>.load (fun _=>default) .halt

def unaryResult (T : Store) (src dst : Bank) (word : Bits) : Store :=
 Function.update (Function.update T src []) dst word.reverse
def binaryResult (T : Store) (b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (leftBank b) []) (rightBank b) []) (resultBank b) word.reverse
def coordinates (j : ℕ) (y : VectorNormRadiusData.Vec) : Store
 | .count=>(natBits j).reverse | .coordinate i=>(RedundantGridTable.encode (y i)).reverse | _=>[]
def initial {qA qD qP qS : ℕ} (j : ℕ) (y : VectorNormRadiusData.Vec) : Config qA qD qP qS :=
 TM2.init rawSlot (input j y).reverse
def finalState (j : ℕ) (y : VectorNormRadiusData.Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output j y).reverse

def drainFee (word : Bits) := word.length^2+3*word.length+3
def literalFee (i : Fin 3) := 2+(literalWord i).length*((literalWord i).length+2)
def budget (j : ℕ) (y : VectorNormRadiusData.Vec) (tA tD tP tS : ℕ) :=
 PaidCountVectorInput.budget j y+drainFee (RedundantGridTable.encode (y 0))+drainFee (RedundantGridTable.encode (y 1))+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (y 2)).length tA+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat 1)) (RedundantGridTable.encode (chartAbs y)) tD+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat 2)) (RedundantGridTable.encode (chartSum y)) tP+
 literalFee 0+literalFee 1+literalFee 2+
 PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (chartSquare y)) (RedundantGridTable.encode (ofNat 2)) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (chartScaledInput j y).length tS+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qA qD qP qS : ℕ}
variable (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (P : TM0.Machine Symbol (Fin (qP+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qA qD qP qS) (ret : Label qA qD qP qS)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program A D P S (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program A D P S) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [frontCode]
private theorem unaryCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (unaryCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [unaryCode]
private theorem binaryCode_inj (b : Bool) : Function.Injective (binaryCode b) := by
 cases b <;> intro a b h <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;>
  simp_all [binaryCode,leftBank,rightBank,resultBank]
private theorem packCode_inj : Function.Injective packCode := by decide

private theorem front_call (j : ℕ) (y : VectorNormRadiusData.Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) (initial j y)
 ⟨some (.drain false 0),default,state (coordinates j y)⟩ (PaidCountVectorInput.budget j y) := by
 have hi:(initial j y : Config qA qD qP qS)=
  ⟨some (.front default),default,state (Function.update (fun _=>[]) .raw (input j y).reverse)⟩ := by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift A D P S frontCode frontCode_inj Label.front (.drain false 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidCountVectorInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidCountVectorInput.source_exec j y) ?_ ?_ ?_
 · intro k;cases k with
   | front k=>cases k <;> rfl
   | vector k=>cases k <;> rfl
 · intro k;rw [PaidCountVectorInput.finalState_eq_updates]
   cases k with
   | front k=>cases k <;> simp [frontCode,state,coordinates,PaidCountVectorInput.countSlot,PaidCountVectorInput.coordinateSlot]
   | vector k=>cases k <;> try (rename_i i;fin_cases i)
               all_goals simp [frontCode,state,coordinates,PaidCountVectorInput.countSlot,PaidCountVectorInput.coordinateSlot]
 · intro k hk;cases k with
   | bank r=>cases r <;> first | rfl | exact (hk (.front .raw) rfl).elim | exact (hk (.front .precision) rfl).elim | exact (hk (.vector (.coordinate _)) rfl).elim
   | front k=>cases k with
     | front k=>cases k <;> rfl
     | vector k=>cases k <;> rfl
   | raw k=>rfl
   | binary k=>rfl
   | pack k=>rfl

private theorem drain_call (T : Store) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (.drain b 0),default,state T⟩
 ⟨some (if b then .absolute default else .drain true 0),default,
  state (Function.update T (drainBank b) [])⟩ (drainFee (T (drainBank b))) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (T (drainBank b)) none
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (T (drainBank b)) none
 refine lift A D P S (fun _ : Fin 1=>.bank (drainBank b)) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain b) _ getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default _ _ _ _ 0 none _ ⟨(T (drainBank b)).length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro i;fin_cases i;rfl
 · intro i;fin_cases i;simp [state]
 · intro k hk;cases k with
   | bank r=>have h:r≠drainBank b:=by intro he;apply hk 0;subst r;rfl
             simp [state,h]
   | _=>rfl

private theorem unary_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q→Label qA qD qP qS) (ret : Label qA qD qP qS)
 (hcode:∀l,program A D P S (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (word out : Bits) (time space : ℕ) (hs:T src=word.reverse) (hd:T dst=[])
 (h:Runs M word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (unaryResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift A D P S (unaryCode src dst) (unaryCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,unaryCode,hs,hd]
 · intro k;cases k <;> simp [state,unaryCode,unaryResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank r=>
     have hs:r≠src:=by intro he;apply hk .raw;subst r;rfl
     have hd:r≠dst:=by intro he;apply hk .output;subst r;rfl
     simp [state,unaryResult,hs,hd]
   | raw k=>cases k <;> rfl
   | front k=>rfl
   | binary k=>rfl
   | pack k=>rfl

private theorem binary_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (b : Bool) (labels : PaidBinaryMachineCall.Label q→Label qA qD qP qS) (ret : Label qA qD qP qS)
 (hcode:∀l,program A D P S (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode b) labels ret getBinary putBinary (PaidBinaryMachineCall.program M l))
 (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T (leftBank b)=left.reverse) (hr:T (rightBank b)=right.reverse) (hd:T (resultBank b)=[])
 (h:Runs M (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (binaryResult T b out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift A D P S (binaryCode b) (binaryCode_inj b) labels ret getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program M) hcode
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec M left right out time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hd]
 · intro k;cases b <;> cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,binaryResult,leftBank,rightBank,resultBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> simp [state,binaryCode,binaryResult,leftBank,rightBank,resultBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠leftBank b:=by intro he;apply hk (.handoff .first);subst r;rfl
     have hr:r≠rightBank b:=by intro he;apply hk (.handoff .second);subst r;rfl
     have hd:r≠resultBank b:=by intro he;apply hk (.call .output);subst r;rfl
     simp [state,binaryResult,hl,hr,hd]
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl
   | _=>rfl

private theorem literal_call (T : Store) (i : Fin 3) (h:T (literalBank i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (.literal i),default,state T⟩
 ⟨some (literalNext i),default,state (Function.update T (literalBank i) (literalWord i).reverse)⟩ (literalFee i) := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h,literalFee]

def packed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .count []) .square []) .scale []) .scaled word.reverse
private theorem pack_call (T : Store) (count square scale : Bits)
 (hc:T .count=count.reverse) (hq:T .square=square.reverse) (hs:T .scale=scale.reverse) (ho:T .scaled=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some (.pack default),default,state T⟩
 ⟨some (.scaled default),default,state (packed T (count++(square++scale)))⟩
 (PaidIndexedScoreInputPack.budget count square scale []) := by
 refine lift A D P S packCode packCode_inj Label.pack (.scaled default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec count square scale []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hc,hq,hs,ho]
 · intro k;cases k <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
 · intro k hk;cases k with
   | bank r=>
     have hc:r≠.count:=by intro he;apply hk .target;subst r;rfl
     have hq:r≠.square:=by intro he;apply hk .precision;subst r;rfl
     have hs:r≠.scale:=by intro he;apply hk .coordinates;subst r;rfl
     have ho:r≠.scaled:=by intro he;apply hk .output;subst r;rfl
     simp [state,packed,hc,hq,hs,ho]
   | pack k=>cases k <;> rfl
   | _=>rfl

/-- Each premise is a run of a fixed child on a word physically produced by
this source. The raw resource wrapper removes all four run premises. -/
theorem source_exec (j : ℕ) (y : VectorNormRadiusData.Vec) (tA sA tD sD tP sP tS sS : ℕ)
 (hA:Runs A (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (chartAbs y)) tA sA)
 (hD:Runs D (chartAddInput y) (RedundantGridTable.encode (chartSum y)) tD sD)
 (hP:Runs P (chartMulInput y) (RedundantGridTable.encode (chartSquare y)) tP sP)
 (hS:Runs S (chartScaledInput j y) (output j y) tS sS) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) (initial j y) ⟨none,default,finalState j y⟩ (budget j y tA tD tP tS) := by
 let T0:=coordinates j y
 let T1:=Function.update T0 (drainBank false) []
 let T2:=Function.update T1 (drainBank true) []
 let T3:=unaryResult T2 (.coordinate 2) .absolute (RedundantGridTable.encode (chartAbs y))
 let T4:=Function.update T3 (literalBank 0) (literalWord 0).reverse
 let T5:=binaryResult T4 false (RedundantGridTable.encode (chartSum y))
 let T6:=Function.update T5 (literalBank 1) (literalWord 1).reverse
 let T7:=binaryResult T6 true (RedundantGridTable.encode (chartSquare y))
 let T8:=Function.update T7 (literalBank 2) (literalWord 2).reverse
 let T9:=packed T8 (chartScaledInput j y)
 let T10:=unaryResult T9 .scaled .output (output j y)
 have e0:=front_call A D P S j y
 have e1:=drain_call A D P S T0 false
 have e2:=drain_call A D P S T1 true
 have e3:=unary_call A D P S A (.coordinate 2) .absolute (by decide) Label.absolute (.literal 0) (fun _=>rfl)
  T2 (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (chartAbs y)) tA sA (by rfl) (by rfl) hA
 have e4:=literal_call A D P S T3 0 (by rfl)
 have e5:=binary_call A D P S D false Label.addition (.literal 1) (fun _=>rfl)
  T4 (RedundantGridTable.encode (ofNat 1)) (RedundantGridTable.encode (chartAbs y))
  (RedundantGridTable.encode (chartSum y)) tD sD (by rfl) (by rfl) (by rfl) hD
 have e6:=literal_call A D P S T5 1 (by rfl)
 have e7:=binary_call A D P S P true Label.product (.literal 2) (fun _=>rfl)
  T6 (RedundantGridTable.encode (ofNat 2)) (RedundantGridTable.encode (chartSum y))
  (RedundantGridTable.encode (chartSquare y)) tP sP (by rfl) (by rfl) (by rfl) hP
 have e8:=literal_call A D P S T7 2 (by rfl)
 have e9:=pack_call A D P S T8 (natBits j) (RedundantGridTable.encode (chartSquare y)) (RedundantGridTable.encode (ofNat 2))
  (by rfl) (by rfl) (by rfl) (by rfl)
 have e10:=unary_call A D P S S .scaled .output (by decide) Label.scaled .done (fun _=>rfl)
  T9 (chartScaledInput j y) (output j y) tS sS (by rfl) (by rfl) hS
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D P S) ⟨some .done,default,state T10⟩
  ⟨none,default,state T10⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed
 have hf:state T10=finalState j y:=by
  funext k;cases k with
  | bank r=>cases r <;> try (rename_i i;fin_cases i)
            all_goals rfl
  | _=>rfl
 rw [hf] at ee
 apply ee.mono
 change _ ≤ PaidCountVectorInput.budget j y+drainFee (RedundantGridTable.encode (y 0))+drainFee (RedundantGridTable.encode (y 1))+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (y 2)).length tA+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat 1)) (RedundantGridTable.encode (chartAbs y)) tD+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat 2)) (RedundantGridTable.encode (chartSum y)) tP+
  literalFee 0+literalFee 1+literalFee 2+
  PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (chartSquare y)) (RedundantGridTable.encode (ofNat 2)) []+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (chartScaledInput j y).length tS+1
 have hd0:drainFee (T0 (drainBank false))=drainFee (RedundantGridTable.encode (y 0)):=by
  change drainFee (RedundantGridTable.encode (y 0)).reverse=_
  simp only [drainFee,List.length_reverse]
 have hd1:drainFee (T1 (drainBank true))=drainFee (RedundantGridTable.encode (y 1)):=by
  change drainFee (RedundantGridTable.encode (y 1)).reverse=_
  simp only [drainFee,List.length_reverse]
 rw [hd0,hd1]
 omega

theorem output_only (j : ℕ) (y : VectorNormRadiusData.Vec) :
 finalState j y outputSlot=(output j y).reverse := by simp [finalState]
theorem outside (j : ℕ) (y : VectorNormRadiusData.Vec) (k : Slot) (h:k≠outputSlot) : finalState j y k=[] := by
 simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidChartUpper

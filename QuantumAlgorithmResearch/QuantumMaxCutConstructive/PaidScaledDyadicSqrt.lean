import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual scaled upper-endpoint source from the original count/q/scale fields.
The original scale is preserved by a real copy. Its square and the normalized
fraction are physically produced before the count is packed for the cold unit
machine; its actual endpoint is multiplied by the preserved scale. The four
fixed raw child contracts are auxiliary source hypotheses, not middle tapes. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicSqrt
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational ScaledDyadicSqrtData
inductive Slot where
 | front (k : PaidScaledDyadicInput.Slot) | copy (k : PaidWordCopy.Slot)
 | square (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | division (k : PaidBinaryMachineCall.Slot)
 | pack (k : PaidIndexedScoreInputPack.Slot) | unit (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | product (k : PaidBinaryMachineCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qA qD qU qP : ℕ) where
 | front (l : PaidScaledDyadicInput.Label) | copy (l : PaidWordCopy.Label)
 | square (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qA) | division (l : PaidBinaryMachineCall.Label qD)
 | pack (l : PaidIndexedScoreInputPack.Label) | unit (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qU)
 | product (l : PaidBinaryMachineCall.Label qP) | done
 deriving DecidableEq,Fintype
instance (qA qD qU qP : ℕ) : Inhabited (Label qA qD qU qP) := ⟨.front default⟩
abbrev Local := PaidScaledDyadicInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qA qD qU qP : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qA qD qU qP) Local
abbrev rawSlot : Slot := .front PaidScaledDyadicInput.rawSlot
abbrev outputSlot : Slot := .product PaidBinaryMachineCall.outputSlot

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidScaledDyadicInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getBinary (v : Local) := v.2.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.front PaidScaledDyadicInput.scaleSlot | .output=>.square Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot | k=>.copy k
def divisionCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.front PaidScaledDyadicInput.qSlot
 | .handoff .second=>.square Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.division k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.front PaidScaledDyadicInput.countSlot | .precision=>.division PaidBinaryMachineCall.outputSlot
 | .output=>.unit Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot | k=>.pack k
def productCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.front PaidScaledDyadicInput.scaleSlot
 | .handoff .second=>.unit Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot | k=>.product k

def program {qA qD qU qP : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (U : TM0.Machine Symbol (Fin (qU+1))) (P : TM0.Machine Symbol (Fin (qP+1))) :
 Label qA qD qU qP→TM2.Stmt (fun _ : Slot=>Bool) (Label qA qD qU qP) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.copy default) getFront putFront (PaidScaledDyadicInput.program l)
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.square default) getIO putIO (PaidWordCopy.program l)
 | .square l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.square Label.square (.division default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A l)
 | .division l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt divisionCode Label.division (.pack default) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.unit default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .unit l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.unit Label.unit (.product default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U l)
 | .product l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt productCode Label.product .done getBinary putBinary (PaidBinaryMachineCall.program P l)
 | .done=>.load (fun _=>default) .halt

def frontBanks (raw count q scale : Bits) (k : PaidScaledDyadicInput.Slot) : Bits :=
 if k=PaidScaledDyadicInput.rawSlot then raw else if k=PaidScaledDyadicInput.countSlot then count
 else if k=PaidScaledDyadicInput.qSlot then q else if k=PaidScaledDyadicInput.scaleSlot then scale else []
def state (raw count q scale squareIn squareOut norm unitIn unitOut result : Bits) : Slot→Bits
 | .front k=>frontBanks raw count q scale k
 | .square .raw=>squareIn | .square .output=>squareOut
 | .division (.call .output)=>norm | .unit .raw=>unitIn | .unit .output=>unitOut
 | .product (.call .output)=>result | _=>[]
def initial {qA qD qU qP : ℕ} (j : ℕ) (q s : Frac) : Config qA qD qU qP :=
 TM2.init rawSlot (ScaledDyadicSqrtData.input j q s).reverse
def finalState (j : ℕ) (q s : Frac) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (ScaledDyadicSqrtData.output q s j).reverse

def budget (j : ℕ) (q s : Frac) (tA tD tU tP : ℕ) := PaidScaledDyadicInput.budget j q s+
 PaidWordCopy.budget (RedundantGridTable.encode s)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode s).length tA+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode q) (RedundantGridTable.encode (squareS s)) tD+
 PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (normalized q s)) [] []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (unitInput j q s).length tU+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode s) (RedundantGridTable.encode (unitEndpoint q s j)) tP+1

private theorem frontBanks_empty (raw : Bits) : frontBanks raw [] [] []=
 Function.update (fun _=>[]) PaidScaledDyadicInput.rawSlot raw := by
 funext k;simp [frontBanks,Function.update_apply]
private theorem frontBanks_final (j : ℕ) (q s : Frac) :
 frontBanks [] (natBits j).reverse (RedundantGridTable.encode q).reverse (RedundantGridTable.encode s).reverse=
 PaidScaledDyadicInput.finalState j q s := by
 rw [PaidScaledDyadicInput.finalState_eq_updates]
 funext k
 by_cases hr:k=PaidScaledDyadicInput.rawSlot
 · subst k;simp [frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 by_cases hc:k=PaidScaledDyadicInput.countSlot
 · subst k;simp [frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 by_cases hq:k=PaidScaledDyadicInput.qSlot
 · subst k;simp [frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 by_cases hs:k=PaidScaledDyadicInput.scaleSlot
 · subst k;simp [frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 simp [frontBanks,hr,hc,hq,hs]

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qA qD qU qP : ℕ}
variable (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (U : TM0.Machine Symbol (Fin (qU+1))) (P : TM0.Machine Symbol (Fin (qP+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qA qD qU qP) (ret : Label qA qD qU qP)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program A D U P (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program A D U P) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_inj : Function.Injective copyCode := by decide
private theorem divisionCode_inj : Function.Injective divisionCode := by decide
private theorem packCode_inj : Function.Injective packCode := by decide
private theorem productCode_inj : Function.Injective productCode := by decide

private theorem front_call (j : ℕ) (q s : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P) (initial j q s)
  ⟨some (.copy default),default,state [] (natBits j).reverse (RedundantGridTable.encode q).reverse
   (RedundantGridTable.encode s).reverse [] [] [] [] [] []⟩ (PaidScaledDyadicInput.budget j q s) := by
 have hi : (initial j q s : Config qA qD qU qP)=
  ⟨some (.front default),default,state (ScaledDyadicSqrtData.input j q s).reverse [] [] [] [] [] [] [] [] []⟩ := by
  unfold initial TM2.init
  congr 1;funext k;cases k with
  | front k=>simp [state,frontBanks_empty,rawSlot,Function.update_apply]
  | copy k=>cases k <;> simp [state,rawSlot]
  | square k=>cases k <;> simp [state,rawSlot]
  | division k=>cases k with | handoff i=>cases i <;> simp [state,rawSlot] | call i=>cases i <;> simp [state,rawSlot]
  | pack k=>cases k <;> simp [state,rawSlot]
  | unit k=>cases k <;> simp [state,rawSlot]
  | product k=>cases k with | handoff i=>cases i <;> simp [state,rawSlot] | call i=>cases i <;> simp [state,rawSlot]
 rw [hi]
 refine lift A D U P Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.copy default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidScaledDyadicInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidScaledDyadicInput.source_exec j q s) ?_ ?_ ?_
 · intro k;change frontBanks _ [] [] [] k=(PaidScaledDyadicInput.initial j q s).stk k
   rw [frontBanks_empty];rfl
 · intro k;change frontBanks _ _ _ _ k=_;rw [frontBanks_final]
 · intro k hk;cases k with
   | front i=>exact (hk i rfl).elim
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> rfl
   | division i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl
   | pack i=>cases i <;> rfl
   | unit i=>cases i <;> rfl
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem copy_call (count qword scale : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.copy default),default,state [] count qword scale.reverse [] [] [] [] [] []⟩
  ⟨some (.square default),default,state [] count qword scale.reverse scale.reverse [] [] [] [] []⟩
  (PaidWordCopy.budget scale) := by
 refine lift A D U P copyCode copyCode_inj Label.copy (.square default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec scale) ?_ ?_ ?_
 · intro k;cases k <;> simp [PaidWordCopy.state,copyCode,state,frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 · intro k;cases k <;> simp [PaidWordCopy.state,PaidWordCopy.finalState,copyCode,state,frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
 · intro k hk;cases k with
   | front i=>rfl
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> first | exact (hk .output rfl).elim | rfl
   | division i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl
   | pack i=>cases i <;> rfl
   | unit i=>cases i <;> rfl
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem square_call (count qword : Bits) (s : Frac) (time space : ℕ)
 (h : Runs A (RedundantGridTable.encode s) (RedundantGridTable.encode (squareS s)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.square default),default,state [] count qword (RedundantGridTable.encode s).reverse (RedundantGridTable.encode s).reverse [] [] [] [] []⟩
  ⟨some (.division default),default,state [] count qword (RedundantGridTable.encode s).reverse [] (RedundantGridTable.encode (squareS s)).reverse [] [] [] []⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode s).length time) := by
 refine lift A D U P Slot.square (fun _ _ h=>Slot.square.inj h) Label.square (.division default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec A _ _ time space h) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | square i=>exact (hk i rfl).elim
   | front i=>rfl
   | copy i=>cases i <;> rfl
   | division i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl
   | pack i=>cases i <;> rfl
   | unit i=>cases i <;> rfl
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem division_call (count scale left right out : Bits) (time space : ℕ)
 (h : Runs D (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.division default),default,state [] count left.reverse scale [] right.reverse [] [] [] []⟩
  ⟨some (.pack default),default,state [] count [] scale [] [] out.reverse [] [] []⟩
  (PaidBinaryMachineCall.budget left right time) := by
 refine lift A D U P divisionCode divisionCode_inj Label.division (.pack default) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program D) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec D _ _ _ time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff i=>cases i <;> simp [PaidBinaryMachineCall.state,divisionCode,state,frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot]
   | call i=>cases i <;> rfl
 · intro k;cases k with
   | handoff i=>cases i <;> simp [PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state,divisionCode,state,frontBanks]
   | call i=>cases i <;> rfl
 · intro k hk;cases k with
   | front i=>
     have hi:i≠PaidScaledDyadicInput.qSlot:=by intro hi;apply hk (.handoff .first);subst i;rfl
     simp [state,frontBanks,hi]
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> first | exact (hk (.handoff .second) rfl).elim | rfl
   | division i=>cases i with
     | handoff i=>cases i <;> rfl
     | call i=>cases i <;> first | exact (hk (.call .output) rfl).elim | rfl
   | pack i=>cases i <;> rfl
   | unit i=>cases i <;> rfl
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem pack_call (j : ℕ) (q s : Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.pack default),default,state [] (natBits j).reverse [] (RedundantGridTable.encode s).reverse [] [] (RedundantGridTable.encode (normalized q s)).reverse [] [] []⟩
  ⟨some (.unit default),default,state [] [] [] (RedundantGridTable.encode s).reverse [] [] [] (unitInput j q s).reverse [] []⟩
  (PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (normalized q s)) [] []) := by
 refine lift A D U P packCode packCode_inj Label.pack (.unit default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec (natBits j) (RedundantGridTable.encode (normalized q s)) [] []) ?_ ?_ ?_
 · intro k;cases k <;> simp [PaidIndexedScoreInputPack.state,packCode,state,frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot]
 · intro k;cases k <;> simp [packCode,state,frontBanks,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,unitInput]
 · intro k hk;cases k with
   | front i=>
     have hi:i≠PaidScaledDyadicInput.countSlot:=by intro hi;apply hk .target;subst i;rfl
     simp [state,frontBanks,hi]
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> rfl
   | division i=>cases i with
     | handoff i=>cases i <;> rfl
     | call i=>cases i <;> first | exact (hk .precision rfl).elim | rfl
   | pack i=>cases i <;> first | exact (hk .coordinates rfl).elim | exact (hk .sign rfl).elim | exact (hk .buffer rfl).elim | rfl
   | unit i=>cases i <;> first | exact (hk .output rfl).elim | rfl
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem unit_call (j : ℕ) (q s : Frac) (time space : ℕ)
 (h : Runs U (unitInput j q s) (RedundantGridTable.encode (unitEndpoint q s j)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.unit default),default,state [] [] [] (RedundantGridTable.encode s).reverse [] [] [] (unitInput j q s).reverse [] []⟩
  ⟨some (.product default),default,state [] [] [] (RedundantGridTable.encode s).reverse [] [] [] [] (RedundantGridTable.encode (unitEndpoint q s j)).reverse []⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (unitInput j q s).length time) := by
 refine lift A D U P Slot.unit (fun _ _ h=>Slot.unit.inj h) Label.unit (.product default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec U _ _ time space h) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | front i=>rfl
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> rfl
   | division i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl
   | pack i=>cases i <;> rfl
   | unit i=>exact (hk i rfl).elim
   | product i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl

private theorem product_call (j : ℕ) (q s : Frac) (time space : ℕ)
 (h : Runs P (productInput q s j) (ScaledDyadicSqrtData.output q s j) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P)
  ⟨some (.product default),default,state [] [] [] (RedundantGridTable.encode s).reverse [] [] [] [] (RedundantGridTable.encode (unitEndpoint q s j)).reverse []⟩
  ⟨some .done,default,state [] [] [] [] [] [] [] [] [] (ScaledDyadicSqrtData.output q s j).reverse⟩
  (PaidBinaryMachineCall.budget (RedundantGridTable.encode s) (RedundantGridTable.encode (unitEndpoint q s j)) time) := by
 refine lift A D U P productCode productCode_inj Label.product .done getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program P) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec P _ _ _ time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff i=>cases i <;> simp [PaidBinaryMachineCall.state,productCode,state,frontBanks,PaidScaledDyadicInput.rawSlot,PaidScaledDyadicInput.countSlot,PaidScaledDyadicInput.qSlot,PaidScaledDyadicInput.scaleSlot]
   | call i=>cases i <;> rfl
 · intro k;cases k with
   | handoff i=>cases i <;> simp [PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state,productCode,state,frontBanks]
   | call i=>cases i <;> rfl
 · intro k hk;cases k with
   | front i=>
     have hi:i≠PaidScaledDyadicInput.scaleSlot:=by intro hi;apply hk (.handoff .first);subst i;rfl
     simp [state,frontBanks,hi]
   | copy i=>cases i <;> rfl
   | square i=>cases i <;> rfl
   | division i=>cases i with | handoff i=>cases i <;> rfl | call i=>cases i <;> rfl
   | pack i=>cases i <;> rfl
   | unit i=>cases i <;> first | exact (hk (.handoff .second) rfl).elim | rfl
   | product i=>cases i with
     | handoff i=>cases i <;> rfl
     | call i=>cases i <;> first | exact (hk (.call .output) rfl).elim | rfl

private theorem clean_state (word : Bits) : state [] [] [] [] [] [] [] [] [] word=Function.update (fun _=>[]) outputSlot word := by
 funext k;cases k with
 | front i=>simp [state,frontBanks,outputSlot]
 | copy i=>cases i <;> simp [state,outputSlot]
 | square i=>cases i <;> simp [state,outputSlot]
 | division i=>cases i with | handoff i=>cases i <;> simp [state,outputSlot] | call i=>cases i <;> simp [state,outputSlot]
 | pack i=>cases i <;> simp [state,outputSlot]
 | unit i=>cases i <;> simp [state,outputSlot]
 | product i=>cases i with | handoff i=>cases i <;> simp [state,outputSlot] | call i=>cases i <;> simp [state,outputSlot]

/-- All four auxiliary contracts concern the fixed machines actually called
on physically produced tapes. The root resource consumer supplies their
uniform implementations, rather than accepting middle values or runs. -/
theorem source_exec (j : ℕ) (q s : Frac) (tA sA tD sD tU sU tP sP : ℕ)
 (hA : Runs A (RedundantGridTable.encode s) (RedundantGridTable.encode (squareS s)) tA sA)
 (hD : Runs D (divisionInput q s) (RedundantGridTable.encode (normalized q s)) tD sD)
 (hU : Runs U (unitInput j q s) (RedundantGridTable.encode (unitEndpoint q s j)) tU sU)
 (hP : Runs P (productInput q s j) (ScaledDyadicSqrtData.output q s j) tP sP) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P) (initial j q s) ⟨none,default,finalState j q s⟩ (budget j q s tA tD tU tP) := by
 have e0:=front_call A D U P j q s
 have e1:=copy_call A D U P (natBits j).reverse (RedundantGridTable.encode q).reverse (RedundantGridTable.encode s)
 have e2:=square_call A D U P (natBits j).reverse (RedundantGridTable.encode q).reverse s tA sA hA
 have e3:=division_call A D U P (natBits j).reverse (RedundantGridTable.encode s).reverse
  (RedundantGridTable.encode q) (RedundantGridTable.encode (squareS s)) (RedundantGridTable.encode (normalized q s)) tD sD hD
 have e4:=pack_call A D U P j q s
 have e5:=unit_call A D U P j q s tU sU hU
 have e6:=product_call A D U P j q s tP sP hP
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A D U P) ⟨some .done,default,state [] [] [] [] [] [] [] [] [] (ScaledDyadicSqrtData.output q s j).reverse⟩
  ⟨none,default,state [] [] [] [] [] [] [] [] [] (ScaledDyadicSqrtData.output q s j).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
 have e:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans ed
 rw [clean_state] at e
 exact e

theorem output_slot (j : ℕ) (q s : Frac) : finalState j q s outputSlot=(ScaledDyadicSqrtData.output q s j).reverse := by simp [finalState]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicSqrt

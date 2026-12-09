import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A real steady-state step for the exact rational clog-ceil. Four physical
copies supply two affine candidates, the natural-fraction converter and strict
comparison. The actual comparison bit selects two real drains and output
packing. The original redundant fraction is retained exactly. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilStep
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Bank where
 | raw | fraction | counter | power | incrementInput | increment | doubleInput | doubled
 | fractionInput | powerFraction | compareRight | flag | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (r : Bank) | front (k : PaidDyadicSqrtInput.Slot) | copy (k : PaidWordCopy.Slot)
 | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | binary (k : PaidBinaryMachineCall.Slot)
 | pack (k : PaidIndexedScoreInputPack.Slot)
 deriving DecidableEq,Fintype
inductive Label (qI qD qF qC : ℕ) where
 | front (l : PaidDyadicSqrtInput.Label) | copy (i : Fin 4) (l : PaidWordCopy.Label)
 | increment (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qI) | doubled (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qD)
 | fraction (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qF) | compare (l : PaidBinaryMachineCall.Label qC)
 | branch | drain (b : Bool) (i : Fin 2) (l : Fin 1)
 | pack (b : Bool) (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qI qD qF qC : ℕ) : Inhabited (Label qI qD qF qC) := ⟨.front default⟩
abbrev Local := PaidDyadicSqrtInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qI qD qF qC : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qI qD qF qC) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
def state (T : Store) : Slot→Bits | .bank r=>T r | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidDyadicSqrtInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getBinary (v : Local) := v.2.2.2
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def frontCode : PaidDyadicSqrtInput.Slot→Slot
 | .raw=>.bank .raw | .field 4=>.bank .counter | .field 5=>.bank .power
 | .pack .output=>.bank .fraction | k=>.front k
def copySource : Fin 4→Bank | 0=>.counter | 1=>.power | 2=>.power | _=>.fraction
def copyTarget : Fin 4→Bank | 0=>.incrementInput | 1=>.doubleInput | 2=>.fractionInput | _=>.compareRight
def copyCode (i : Fin 4) : PaidWordCopy.Slot→Slot
 | .source=>.bank (copySource i) | .output=>.bank (copyTarget i) | k=>.copy k
def unaryCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def compareCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank .powerFraction | .handoff .second=>.bank .compareRight
 | .call .output=>.bank .flag | k=>.binary k
def loser (b : Bool) (i : Fin 2) : Bank :=
 if b then (if i=0 then .counter else .power) else (if i=0 then .increment else .doubled)
def winnerCounter (b : Bool) : Bank := if b then .increment else .counter
def winnerPower (b : Bool) : Bank := if b then .doubled else .power
def packCode (b : Bool) : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .fraction | .precision=>.bank (winnerCounter b)
 | .coordinates=>.bank (winnerPower b) | .output=>.bank .output | k=>.pack k
def afterCopy {qI qD qF qC : ℕ} : Fin 4→Label qI qD qF qC
 | 0=>.increment default | 1=>.doubled default | 2=>.fraction default | _=>.compare default
def afterDrain {qI qD qF qC : ℕ} (b : Bool) (i : Fin 2) : Label qI qD qF qC :=
 if i=0 then .drain b 1 0 else .pack b default

def program {qI qD qF qC : ℕ}
 (I : TM0.Machine Symbol (Fin (qI+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) (C : TM0.Machine Symbol (Fin (qC+1))) :
 Label qI qD qF qC→TM2.Stmt (fun _ : Slot=>Bool) (Label qI qD qF qC) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.copy 0 default) getFront putFront (PaidDyadicSqrtInput.program l)
 | .copy i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode i) (Label.copy i) (afterCopy i) getIO putIO (PaidWordCopy.program l)
 | .increment l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode .incrementInput .increment) Label.increment (.copy 1 default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program I l)
 | .doubled l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode .doubleInput .doubled) Label.doubled (.copy 2 default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D l)
 | .fraction l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode .fractionInput .powerFraction) Label.fraction (.copy 3 default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program F l)
 | .compare l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt compareCode Label.compare .branch getBinary putBinary (PaidBinaryMachineCall.program C l)
 | .branch=>.pop (.bank .flag) putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain true 0 0)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain false 0 0))))
 | .drain b i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>Slot.bank (loser b i)) (Label.drain b i) (afterDrain b i) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .pack b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode b) (Label.pack b) .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt

def copied (T : Store) (i : Fin 4) : Store := Function.update T (copyTarget i) (T (copySource i))
def unaryResult (T : Store) (src dst : Bank) (out : Bits) : Store := Function.update (Function.update T src []) dst out.reverse
def frontResult (T : Store) (q : Frac) (k p : ℕ) : Store :=
 Function.update (Function.update (Function.update (Function.update T .raw []) .fraction (RedundantGridTable.encode q).reverse)
  .counter (natBits k).reverse) .power (natBits p).reverse
def compared (T : Store) (out : Bits) : Store :=
 Function.update (Function.update (Function.update T .powerFraction []) .compareRight []) .flag out.reverse
def branched (T : Store) : Store := Function.update T .flag []
def drained (T : Store) (b : Bool) (i : Fin 2) : Store := Function.update T (loser b i) []
def packed (T : Store) (b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .fraction []) (winnerCounter b) []) (winnerPower b) []) .output word.reverse

def input (q : Frac) (k p : ℕ) := ClogCeilData.encode q (k,p)
def selectedWord (q : Frac) (k p : ℕ) (b : Bool) :=
 RedundantGridTable.encode q++(natBits (if b then k+1 else k)++natBits (if b then 2*p else p))
def initial {qI qD qF qC : ℕ} (q : Frac) (k p : ℕ) : Config qI qD qF qC := TM2.init rawSlot (input q k p).reverse
def finalState (q : Frac) (k p : ℕ) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (ClogCeilData.encode q (ClogCeilData.step q (k,p))).reverse
def drainFee (bits : Bits) := bits.length^2+3*bits.length+3
def budget (q : Frac) (k p tI tD tF tC : ℕ) :=
 PaidDyadicSqrtInput.budget q k p+
 PaidWordCopy.budget (natBits k)+2*PaidWordCopy.budget (natBits p)+PaidWordCopy.budget (RedundantGridTable.encode q)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length tI+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits p).length tD+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits p).length tF+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat p)) (RedundantGridTable.encode q) tC+20+
 drainFee (natBits k)+drainFee (natBits p)+drainFee (natBits (k+1))+drainFee (natBits (2*p))+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits k) (natBits p) []+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits (k+1)) (natBits (2*p)) []+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qI qD qF qC : ℕ}
variable (I : TM0.Machine Symbol (Fin (qI+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) (C : TM0.Machine Symbol (Fin (qC+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qI qD qF qC) (ret : Label qI qD qF qC)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program I D F C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program I D F C) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem frontCode_inj : Function.Injective frontCode := by decide
private theorem copyCode_inj (i : Fin 4) : Function.Injective (copyCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> simp_all [copyCode,copySource,copyTarget]
private theorem unaryCode_inj (src dst : Bank) (hne:src≠dst) : Function.Injective (unaryCode src dst) := by
 intro a b h;cases a <;> cases b <;> simp_all [unaryCode]
private theorem compareCode_inj : Function.Injective compareCode := by decide
private theorem packCode_inj (b : Bool) : Function.Injective (packCode b) := by cases b <;> decide

private theorem front_call (T : Store) (q : Frac) (k p : ℕ)
 (hr:T .raw=(input q k p).reverse) (hq:T .fraction=[]) (hk:T .counter=[]) (hp:T .power=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (.front default),default,state T⟩
  ⟨some (.copy 0 default),default,state (frontResult T q k p)⟩ (PaidDyadicSqrtInput.budget q k p) := by
 refine lift I D F C frontCode frontCode_inj Label.front (.copy 0 default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidDyadicSqrtInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidDyadicSqrtInput.source_exec q k p) ?_ ?_ ?_
 · intro j;cases j with
   | raw=>exact hr
   | field i=>fin_cases i <;> first | exact hk | exact hp | rfl
   | pack j=>cases j <;> first | exact hq | rfl
   | _=>rfl
 · intro j;cases j with
   | field i=>fin_cases i <;> rfl
   | pack j=>cases j <;> rfl
   | _=>rfl
 · intro j hj;cases j with
   | bank r=>cases r with
     | raw=>exact (hj .raw rfl).elim
     | fraction=>exact (hj (.pack .output) rfl).elim
     | counter=>exact (hj (.field 4) rfl).elim
     | power=>exact (hj (.field 5) rfl).elim
     | _=>rfl
   | front j=>cases j with | field i=>fin_cases i <;> rfl | pack j=>cases j <;> rfl | _=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

private theorem copy_call (i : Fin 4) (T : Store) (bits : Bits)
 (hs:T (copySource i)=bits.reverse) (hd:T (copyTarget i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (.copy i default),default,state T⟩
  ⟨some (afterCopy i),default,state (copied T i)⟩ (PaidWordCopy.budget bits) := by
 refine lift I D F C (copyCode i) (copyCode_inj i) (Label.copy i) (afterCopy i) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec bits) ?_ ?_ ?_
 · intro j;cases j <;> simp [copyCode,state,PaidWordCopy.state,hs,hd]
 · have hne:copySource i≠copyTarget i:=by fin_cases i <;> decide
   intro j
   cases j with
   | source=>
     change Function.update T (copyTarget i) (T (copySource i)) (copySource i)=bits.reverse
     rw [Function.update_of_ne hne]
     exact hs
   | output=>
     change Function.update T (copyTarget i) (T (copySource i)) (copyTarget i)=bits.reverse
     rw [Function.update_self]
     exact hs
   | _=>rfl
 · intro j hj;cases j with
   | bank r=>
     have hr:r≠copyTarget i:=by intro hr;apply hj .output;subst r;rfl
     simp [state,copied,hr]
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

private theorem unary_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM→Label qI qD qF qC) (ret : Label qI qD qF qC)
 (hcode:∀l,program I D F C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (unaryCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (bits out : Bits) (time space : ℕ)
 (hs:T src=bits.reverse) (hd:T dst=[]) (h:Runs M bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (unaryResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time) := by
 refine lift I D F C (unaryCode src dst) (unaryCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M bits out time space h) ?_ ?_ ?_
 · intro j;cases j <;> simp [state,unaryCode,hs,hd]
 · intro j;cases j <;> simp [state,unaryCode,unaryResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro j hj;cases j with
   | bank r=>
     have hi:r≠src:=by intro hr;apply hj .raw;subst r;rfl
     have ho:r≠dst:=by intro hr;apply hj .output;subst r;rfl
     simp [state,unaryResult,hi,ho]
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

private theorem compare_call (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T .powerFraction=left.reverse) (hr:T .compareRight=right.reverse) (ho:T .flag=[])
 (h:Runs C (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (.compare default),default,state T⟩
  ⟨some .branch,default,state (compared T out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift I D F C compareCode compareCode_inj Label.compare .branch getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program C) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec C left right out time space h) ?_ ?_ ?_
 · intro j;cases j with
   | handoff j=>cases j <;> simp [state,compareCode,PaidBinaryMachineCall.state,hl,hr]
   | call j=>cases j <;> simp [state,compareCode,PaidBinaryMachineCall.state,ho]
 · intro j;cases j with
   | handoff j=>cases j <;> simp [state,compareCode,compared,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call j=>cases j <;> simp [state,compareCode,compared,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro j hj;cases j with
   | bank r=>
     have h0:r≠.powerFraction:=by intro hr;apply hj (.handoff .first);subst r;rfl
     have h1:r≠.compareRight:=by intro hr;apply hj (.handoff .second);subst r;rfl
     have h2:r≠.flag:=by intro hr;apply hj (.call .output);subst r;rfl
     simp [state,compared,h0,h1,h2]
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

private theorem branch_call (T : Store) (b : Bool) (h:T .flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some .branch,default,state T⟩
  ⟨some (.drain b 0 0),default,state (branched T)⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,getIO,h,branched]
   all_goals constructor
   all_goals first | rfl | (funext j;cases j with
     | bank r=>cases r <;> rfl
     | _=>rfl)
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,h,putIO,getIO]

private theorem drain_call (T : Store) (b : Bool) (i : Fin 2) (word : Bits) (h:T (loser b i)=word.reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (.drain b i 0),default,state T⟩
  ⟨some (afterDrain b i),default,state (drained T b i)⟩ (drainFee word) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run word.reverse (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock word.reverse (getIO default)
 simp only [List.length_reverse] at hc
 refine lift I D F C (fun _ : Fin 1=>Slot.bank (loser b i)) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain b i) (afterDrain b i) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default _ _ _ _ 0 none _
  ⟨word.length+1,by simpa only [List.length_reverse] using hr,hc.le⟩ ?_ ?_ ?_
 · intro j;fin_cases j;exact h
 · intro j;fin_cases j;simp [state,drained]
 · intro j hj;cases j with
   | bank r=>
     have hi:r≠loser b i:=by intro hr;apply hj 0;subst r;rfl
     simp [state,drained,hi]
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

private theorem pack_call (T : Store) (b : Bool) (qword counter power : Bits)
 (hq:T .fraction=qword.reverse) (hk:T (winnerCounter b)=counter.reverse)
 (hp:T (winnerPower b)=power.reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some (.pack b default),default,state T⟩
  ⟨some .done,default,state (packed T b (qword++(counter++power)))⟩
  (PaidIndexedScoreInputPack.budget qword counter power []) := by
 refine lift I D F C (packCode b) (packCode_inj b) (Label.pack b) .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec qword counter power []) ?_ ?_ ?_
 · intro j;cases j with
   | target=>exact hq
   | precision=>exact hk
   | coordinates=>exact hp
   | output=>exact ho
   | _=>rfl
 · intro j;cases b <;> cases j <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,winnerCounter,winnerPower]
 · intro j hj;cases j with
   | bank r=>
     have hf:r≠.fraction:=by intro hr;apply hj .target;subst r;rfl
     have hk:r≠winnerCounter b:=by intro hr;apply hj .precision;subst r;rfl
     have hp:r≠winnerPower b:=by intro hr;apply hj .coordinates;subst r;rfl
     have ho:r≠.output:=by intro hr;apply hj .output;subst r;rfl
     simp [state,packed,hf,hk,hp,ho]
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl

/-- All fixed child executions are on the actual words produced by this
source. The resource theorem chooses their uniform implementations internally. -/
theorem source_exec (q : Frac) (k p tI sI tD sD tF sF tC sC : ℕ)
 (hI:Runs I (natBits k) (natBits (k+1)) tI sI)
 (hD:Runs D (natBits p) (natBits (2*p)) tD sD)
 (hF:Runs F (natBits p) (RedundantGridTable.encode (ofNat p)) tF sF)
 (hC:Runs C (RedundantGridTable.encode (ofNat p)++RedundantGridTable.encode q) [ClogCeilData.guard q (k,p)] tC sC) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) (initial q k p) ⟨none,default,finalState q k p⟩ (budget q k p tI tD tF tC) := by
 let b:=ClogCeilData.guard q (k,p)
 let T0:Store:=Function.update (fun _=>[]) .raw (input q k p).reverse
 let T1:=frontResult T0 q k p
 let T2:=copied T1 0
 let T3:=unaryResult T2 .incrementInput .increment (natBits (k+1))
 let T4:=copied T3 1
 let T5:=unaryResult T4 .doubleInput .doubled (natBits (2*p))
 let T6:=copied T5 2
 let T7:=unaryResult T6 .fractionInput .powerFraction (RedundantGridTable.encode (ofNat p))
 let T8:=copied T7 3
 let T9:=compared T8 [b]
 let T10:=branched T9
 let T11:=drained T10 b 0
 let T12:=drained T11 b 1
 let word:=selectedWord q k p b
 let T13:=packed T12 b word
 have hi:(initial q k p : Config qI qD qF qC)=⟨some (.front default),default,state T0⟩:=by
  unfold initial TM2.init
  congr 1;funext j;cases j <;> simp [state,T0,rawSlot,Function.update_apply]
 have e0:=front_call I D F C T0 q k p rfl rfl rfl rfl
 have e1:=copy_call I D F C 0 T1 (natBits k) rfl rfl
 have e2:=unary_call I D F C I .incrementInput .increment (by decide) Label.increment (.copy 1 default) (fun _=>rfl)
  T2 (natBits k) (natBits (k+1)) tI sI rfl rfl hI
 have e3:=copy_call I D F C 1 T3 (natBits p) rfl rfl
 have e4:=unary_call I D F C D .doubleInput .doubled (by decide) Label.doubled (.copy 2 default) (fun _=>rfl)
  T4 (natBits p) (natBits (2*p)) tD sD rfl rfl hD
 have e5:=copy_call I D F C 2 T5 (natBits p) rfl rfl
 have e6:=unary_call I D F C F .fractionInput .powerFraction (by decide) Label.fraction (.copy 3 default) (fun _=>rfl)
  T6 (natBits p) (RedundantGridTable.encode (ofNat p)) tF sF rfl rfl hF
 have e7:=copy_call I D F C 3 T7 (RedundantGridTable.encode q) rfl rfl
 have e8:=compare_call I D F C T8 (RedundantGridTable.encode (ofNat p)) (RedundantGridTable.encode q) [b] tC sC rfl rfl rfl hC
 have e9:=branch_call I D F C T9 b rfl
 have e10:=drain_call I D F C T10 b 0 (if b then natBits k else natBits (k+1)) (by cases b <;> rfl)
 have e11:=drain_call I D F C T11 b 1 (if b then natBits p else natBits (2*p)) (by
   change Function.update T10 (loser b 0) [] (loser b 1)=_
   rw [Function.update_of_ne (by cases b <;> decide : loser b 1≠loser b 0)]
   cases b <;> rfl)
 have e12:=pack_call I D F C T12 b (RedundantGridTable.encode q) (natBits (if b then k+1 else k))
  (natBits (if b then 2*p else p)) (by
   change Function.update (Function.update T10 (loser b 0) []) (loser b 1) [] .fraction=_
   rw [Function.update_of_ne (by cases b <;> decide : Bank.fraction≠loser b 1),
    Function.update_of_ne (by cases b <;> decide : Bank.fraction≠loser b 0)]
   rfl) (by
   change Function.update (Function.update T10 (loser b 0) []) (loser b 1) [] (winnerCounter b)=_
   rw [Function.update_of_ne (by cases b <;> decide : winnerCounter b≠loser b 1),
    Function.update_of_ne (by cases b <;> decide : winnerCounter b≠loser b 0)]
   cases b <;> rfl) (by
   change Function.update (Function.update T10 (loser b 0) []) (loser b 1) [] (winnerPower b)=_
   rw [Function.update_of_ne (by cases b <;> decide : winnerPower b≠loser b 1),
    Function.update_of_ne (by cases b <;> decide : winnerPower b≠loser b 0)]
   cases b <;> rfl) (by
   change Function.update (Function.update T10 (loser b 0) []) (loser b 1) [] .output=[]
   rw [Function.update_of_ne (by cases b <;> decide : Bank.output≠loser b 1),
    Function.update_of_ne (by cases b <;> decide : Bank.output≠loser b 0)]
   rfl)
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F C) ⟨some .done,default,state T13⟩ ⟨none,default,state T13⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans ed)
 have hf:state T13=finalState q k p:=by
  have hw:word=ClogCeilData.encode q (ClogCeilData.step q (k,p)):=by
   dsimp only [word,selectedWord,b]
   cases h:ClogCeilData.guard q (k,p) <;> simp [ClogCeilData.step,h,ClogCeilData.encode]
  have hc:state T13=Function.update (fun _=>[]) outputSlot word.reverse:=by
   dsimp only [T13,T12,T11,T10,T9,T8,T7,T6,T5,T4,T3,T2,T1,T0,packed,drained,branched,compared,copied,
    unaryResult,frontResult,copySource,copyTarget,winnerCounter,winnerPower,loser]
   funext j
   cases j with
   | bank r=>cases r <;> cases b <;> rfl
   | front j=>rfl
   | copy j=>rfl
   | unary j=>rfl
   | binary j=>rfl
   | pack j=>rfl
  rw [hc,hw]
  rfl
 rw [hf,←hi] at ee
 apply ee.mono
 unfold budget
 cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ee ⊢ <;> omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilStep

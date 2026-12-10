import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCountVectorInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual frame quotients from the original count and three fractions.
A real whole-word copy supplies the chart machine; the original word is parsed.
Its count is drained and its last coordinate is consumed by the sign machine.
Two chart copies and the original chart feed three total divisions. Only the
three exact quotient banks and the actual singleton sign remain. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameQuotients
open VectorNormRadiusData (Vec)
inductive Bank where
 | raw | chartInput | chart | count | coordinate (i : Fin 3)
 | denominator (i : Fin 2) | quotient (i : Fin 3) | two | flag
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (r : Bank) | front (k : PaidCountVectorInput.Slot)
 | copy (k : PaidWordCopy.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | binary (k : PaidBinaryMachineCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qC qS qV : ℕ) where
 | copyInput (l : PaidWordCopy.Label) | chart (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qC)
 | front (l : PaidCountVectorInput.Label) | drainCount (l : Fin 1)
 | sign (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS) | copyDen (i : Fin 2) (l : PaidWordCopy.Label)
 | divide (i : Fin 3) (l : PaidBinaryMachineCall.Label qV) | literal | done
 deriving DecidableEq,Fintype
instance (qC qS qV : ℕ) : Inhabited (Label qC qS qV) := ⟨.copyInput default⟩
abbrev Local := PaidCountVectorInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qC qS qV : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qC qS qV) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev r0Slot : Slot := .bank (.quotient 0)
abbrev r1Slot : Slot := .bank (.quotient 1)
abbrev majorSlot : Slot := .bank (.quotient 2)
abbrev flagSlot : Slot := .bank .flag

def state (T : Store) : Slot→Bits | .bank r=>T r | _=>[]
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
def copyCode (src dst : Bank) : PaidWordCopy.Slot→Slot
 | .source=>.bank src | .output=>.bank dst | k=>.copy k
def rawCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def leftBank : Fin 3→Bank | 0=>.coordinate 0 | 1=>.coordinate 1 | _=>.chart
def rightBank : Fin 3→Bank | 0=>.denominator 0 | 1=>.denominator 1 | _=>.two
def binaryCode (i : Fin 3) : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank (leftBank i) | .handoff .second=>.bank (rightBank i)
 | .call .output=>.bank (.quotient i) | k=>.binary k
def afterDivide {qC qS qV : ℕ} : Fin 3→Label qC qS qV
 | 0=>.copyDen 1 default | 1=>.literal | _=>.done

def program {qC qS qV : ℕ}
 (C : TM0.Machine Symbol (Fin (qC+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (V : TM0.Machine Symbol (Fin (qV+1))) :
 Label qC qS qV→TM2.Stmt (fun _ : Slot=>Bool) (Label qC qS qV) Local
 | .copyInput l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode .raw .chartInput) Label.copyInput (.chart default) getIO putIO (PaidWordCopy.program l)
 | .chart l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .chartInput .chart) Label.chart (.front default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program C l)
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.drainCount 0) getFront putFront (PaidCountVectorInput.program l)
 | .drainCount l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>.bank .count) Label.drainCount (.sign default) getIO putIO (Normalization.drainProgram l)
 | .sign l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode (.coordinate 2) .flag) Label.sign (.copyDen 0 default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .copyDen i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode .chart (.denominator i)) (Label.copyDen i) (.divide i.castSucc default) getIO putIO (PaidWordCopy.program l)
 | .divide i l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (binaryCode i) (Label.divide i) (afterDivide i) getBinary putBinary (PaidBinaryMachineCall.program V l)
 | .literal=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .two) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)) (.goto (fun _=>.divide 2 default))
 | .done=>.load (fun _=>default) .halt

def copied (T : Store) (src dst : Bank) : Store := Function.update T dst (T src)
def rawResult (T : Store) (src dst : Bank) (out : Bits) : Store := Function.update (Function.update T src []) dst out.reverse
def frontResult (T : Store) (j : ℕ) (x : Vec) : Store :=
 Function.update (Function.update (Function.update (Function.update (Function.update T .raw []) .count (natBits j).reverse)
  (.coordinate 0) (RedundantGridTable.encode (x 0)).reverse) (.coordinate 1) (RedundantGridTable.encode (x 1)).reverse)
  (.coordinate 2) (RedundantGridTable.encode (x 2)).reverse
def divided (T : Store) (i : Fin 3) (out : Bits) : Store :=
 Function.update (Function.update (Function.update T (leftBank i) []) (rightBank i) []) (.quotient i) out.reverse

def initial {qC qS qV : ℕ} (j : ℕ) (y : Vec) : Config qC qS qV := TM2.init rawSlot (FrameMatrixData.input j y).reverse
def finalState (j : ℕ) (y : Vec) : Slot→Bits := state (fun r=>match r with
 | .quotient i=>(RedundantGridTable.encode (FrameMatrixData.quotient j y i)).reverse
 | .flag=>[FrameMatrixData.south y] | _=>[])
def drainFee (word : Bits) := word.length^2+3*word.length+3
def literalFee : ℕ := 2+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length *
 ((RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length+2)
def budget (j : ℕ) (y : Vec) (tC tS : ℕ) (tV : Fin 3→ℕ) :=
 PaidWordCopy.budget (FrameMatrixData.input j y)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (FrameMatrixData.input j y).length tC+
 PaidCountVectorInput.budget j y+drainFee (natBits j)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (y 2)).length tS+
 2*PaidWordCopy.budget (RedundantGridTable.encode (FrameMatrixData.D j y))+
 ∑i,PaidBinaryMachineCall.budget (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y i))
  (RedundantGridTable.encode (FrameMatrixData.divisionRight j y i)) (tV i)+literalFee+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qC qS qV : ℕ}
variable (C : TM0.Machine Symbol (Fin (qC+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (V : TM0.Machine Symbol (Fin (qV+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qC qS qV) (ret : Label qC qS qV)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program C S V (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program C S V) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem copyCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (copyCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [copyCode]
private theorem rawCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (rawCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [rawCode]
private theorem frontCode_inj : Function.Injective frontCode := by
 intro a b h;cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [frontCode]
private theorem binaryCode_inj (i : Fin 3) : Function.Injective (binaryCode i) := by
 fin_cases i <;> intro a b h <;> cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [binaryCode,leftBank,rightBank]

private theorem copy_call (src dst : Bank) (hne:src≠dst)
 (labels : PaidWordCopy.Label→Label qC qS qV) (ret : Label qC qS qV)
 (hcode:∀l,program C S V (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode src dst) labels ret getIO putIO (PaidWordCopy.program l))
 (T : Store) (bits : Bits) (hs:T src=bits.reverse) (hd:T dst=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (copied T src dst)⟩ (PaidWordCopy.budget bits) := by
 refine lift C S V (copyCode src dst) (copyCode_inj src dst hne) labels ret getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program hcode
  default _ _ _ _ default default _ (PaidWordCopy.source_exec bits) ?_ ?_ ?_
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.state,hs,hd]
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.finalState,PaidWordCopy.state,copied,hne,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠dst:=by intro hr;apply hk .output;subst r;rfl
     simp [state,copied,hr]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl


private theorem raw_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM→Label qC qS qV) (ret : Label qC qS qV)
 (hcode:∀l,program C S V (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (bits out : Bits) (time space : ℕ) (hs:T src=bits.reverse) (hd:T dst=[])
 (h:Runs M bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (rawResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time) := by
 refine lift C S V (rawCode src dst) (rawCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M bits out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,hd]
 · intro k;cases k <;> simp [state,rawCode,rawResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank r=>
     have hi:r≠src:=by intro hr;apply hk .raw;subst r;rfl
     have ho:r≠dst:=by intro hr;apply hk .output;subst r;rfl
     simp [state,rawResult,hi,ho]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl

private theorem front_call (T : Store) (j : ℕ) (x : Vec)
 (hr:T .raw=(FrameMatrixData.input j x).reverse) (hc:T .count=[]) (hx:∀i,T (.coordinate i)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (.front default),default,state T⟩
  ⟨some (.drainCount 0),default,state (frontResult T j x)⟩ (PaidCountVectorInput.budget j x) := by
 refine lift C S V frontCode frontCode_inj Label.front (.drainCount 0) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidCountVectorInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidCountVectorInput.source_exec j x) ?_ ?_ ?_
 · intro k;cases k with
   | front k=>cases k with
     | raw=>exact hr
     | precision=>exact hc
     | _=>rfl
   | vector k=>cases k with
     | coordinate i=>exact hx i
     | _=>rfl
 · intro k;cases k with
   | front k=>cases k <;> rfl
   | vector k=>cases k with
     | coordinate i=>fin_cases i <;> rfl
     | _=>rfl
 · intro k hk;cases k with
   | bank r=>cases r with
     | raw=>exact (hk (.front .raw) rfl).elim
     | count=>exact (hk (.front .precision) rfl).elim
     | coordinate i=>exact (hk (.vector (.coordinate i)) rfl).elim
     | _=>rfl
   | front k=>cases k with | front k=>cases k <;> rfl | vector k=>cases k <;> rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl

private theorem division_call (i : Fin 3) (T : Store) (left right out : Bits) (time space : ℕ)
 (hl:T (leftBank i)=left.reverse) (hr:T (rightBank i)=right.reverse) (hd:T (.quotient i)=[])
 (h:Runs V (left++right) out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (.divide i default),default,state T⟩
  ⟨some (afterDivide i),default,state (divided T i out)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift C S V (binaryCode i) (binaryCode_inj i) (Label.divide i) (afterDivide i) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program V) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec V left right out time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,binaryCode,PaidBinaryMachineCall.state,hd]
 · intro k;fin_cases i <;> cases k with
   | handoff k=>cases k <;> simp [state,binaryCode,divided,rightBank,leftBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
   | call k=>cases k <;> simp [state,binaryCode,divided,rightBank,leftBank,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠leftBank i:=by intro hr;apply hk (.handoff .first);subst r;rfl
     have hr:r≠rightBank i:=by intro hr;apply hk (.handoff .second);subst r;rfl
     have hd:r≠.quotient i:=by intro hr;apply hk (.call .output);subst r;rfl
     simp [state,divided,hl,hr,hd]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl


private theorem drain_call (T : Store) (word : Bits) (h:T .count=word.reverse) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some (.drainCount 0),default,state T⟩
  ⟨some (.sign default),default,state (Function.update T .count [])⟩ (drainFee word) := by
 have hr:=Normalization.drain_run word.reverse (getIO default)
 have hc:=Normalization.drain_clock word.reverse (getIO default)
 simp only [List.length_reverse] at hc
 refine lift C S V (fun _ : Fin 1=>.bank .count) (fun _ _ _=>Subsingleton.elim _ _)
  Label.drainCount (.sign default) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Normalization.drainProgram (fun _=>rfl) default _ _ _ _ 0 none _
  ⟨word.length+1,by simpa only [List.length_reverse] using hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;exact h
 · intro k;fin_cases k;rfl
 · intro k hk;cases k with
   | bank r=>have hh:r≠.count:=by intro hh;apply hk 0;subst r;rfl
             simp [state,hh]
   | front k=>rfl
   | copy k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
   | binary k=>cases k with | handoff k=>cases k <;> rfl | call k=>cases k <;> rfl

private theorem literal_call (T : Store) (h:T .two=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some .literal,default,state T⟩
  ⟨some (.divide 2 default),default,state (Function.update T .two (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse)⟩
  literalFee := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
   simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2
   funext k
   cases k <;> simp [state,Function.update_apply,h]
 · simp [literalFee,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h]

/-- Auxiliary contracts concern the fixed children on their actual produced
words. The sole entry is still the original count and twelve vector fields. -/
theorem source_exec (j : ℕ) (y : Vec) (tC sC tS sS : ℕ) (tV sV : Fin 3→ℕ)
 (hC:Runs C (FrameMatrixData.input j y) (RedundantGridTable.encode (FrameMatrixData.D j y)) tC sC)
 (hS:Runs S (RedundantGridTable.encode (y 2)) [FrameMatrixData.south y] tS sS)
 (hV:∀i,Runs V (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y i)++
  RedundantGridTable.encode (FrameMatrixData.divisionRight j y i))
  (RedundantGridTable.encode (FrameMatrixData.quotient j y i)) (tV i) (sV i)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) (initial j y) ⟨none,default,finalState j y⟩ (budget j y tC tS tV) := by
 let T0:Store:=Function.update (fun _=>[]) .raw (FrameMatrixData.input j y).reverse
 let T1:=copied T0 .raw .chartInput
 let T2:=rawResult T1 .chartInput .chart (RedundantGridTable.encode (FrameMatrixData.D j y))
 let T3:=frontResult T2 j y
 let T4:=Function.update T3 .count []
 let T5:=rawResult T4 (.coordinate 2) .flag [FrameMatrixData.south y]
 let T6:=copied T5 .chart (.denominator 0)
 let T7:=divided T6 0 (RedundantGridTable.encode (FrameMatrixData.quotient j y 0))
 let T8:=copied T7 .chart (.denominator 1)
 let T9:=divided T8 1 (RedundantGridTable.encode (FrameMatrixData.quotient j y 1))
 let T10:=Function.update T9 .two (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse
 let T11:=divided T10 2 (RedundantGridTable.encode (FrameMatrixData.quotient j y 2))
 have hi:(initial j y : Config qC qS qV)=⟨some (.copyInput default),default,state T0⟩:=by
  unfold initial TM2.init
  congr 1;funext k;cases k <;> simp [state,T0,rawSlot,Function.update_apply]
 have e0:=copy_call C S V .raw .chartInput (by decide) Label.copyInput (.chart default) (fun _=>rfl)
  T0 (FrameMatrixData.input j y) rfl rfl
 have e1:=raw_call C S V C .chartInput .chart (by decide) Label.chart (.front default) (fun _=>rfl)
  T1 (FrameMatrixData.input j y) (RedundantGridTable.encode (FrameMatrixData.D j y)) tC sC rfl rfl hC
 have e2:=front_call C S V T2 j y rfl rfl (by intro i;rfl)
 have e3:=drain_call C S V T3 (natBits j) rfl
 have e4:=raw_call C S V S (.coordinate 2) .flag (by decide) Label.sign (.copyDen 0 default) (fun _=>rfl)
  T4 (RedundantGridTable.encode (y 2)) [FrameMatrixData.south y] tS sS rfl rfl hS
 have e5:=copy_call C S V .chart (.denominator 0) (by decide) (Label.copyDen 0) (.divide 0 default) (fun _=>rfl)
  T5 (RedundantGridTable.encode (FrameMatrixData.D j y)) rfl rfl
 have e6:=division_call C S V 0 T6 (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y 0))
  (RedundantGridTable.encode (FrameMatrixData.divisionRight j y 0)) (RedundantGridTable.encode (FrameMatrixData.quotient j y 0))
  (tV 0) (sV 0) rfl rfl rfl (hV 0)
 have e7:=copy_call C S V .chart (.denominator 1) (by decide) (Label.copyDen 1) (.divide 1 default) (fun _=>rfl)
  T7 (RedundantGridTable.encode (FrameMatrixData.D j y)) rfl rfl
 have e8:=division_call C S V 1 T8 (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y 1))
  (RedundantGridTable.encode (FrameMatrixData.divisionRight j y 1)) (RedundantGridTable.encode (FrameMatrixData.quotient j y 1))
  (tV 1) (sV 1) rfl rfl rfl (hV 1)
 have e9:=literal_call C S V T9 rfl
 have e10:=division_call C S V 2 T10 (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y 2))
  (RedundantGridTable.encode (FrameMatrixData.divisionRight j y 2)) (RedundantGridTable.encode (FrameMatrixData.quotient j y 2))
  (tV 2) (sV 2) rfl rfl rfl (hV 2)
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program C S V) ⟨some .done,default,state T11⟩ ⟨none,default,state T11⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed)
 have hf:state T11=finalState j y:=by
  funext k
  cases k with
  | bank r=>cases r with
    | coordinate i=>fin_cases i <;> rfl
    | denominator i=>fin_cases i <;> rfl
    | quotient i=>fin_cases i <;> rfl
    | _=>rfl
  | front k=>rfl
  | copy k=>rfl
  | unary k=>rfl
  | binary k=>rfl
 rw [hf,←hi] at ee
 apply ee.mono
 unfold budget
 rw [Fin.sum_univ_three]
 omega

theorem initial_state (j : ℕ) (y : Vec) : (initial j y : Config qC qS qV).stk=
 Function.update (fun _=>[]) rawSlot (FrameMatrixData.input j y).reverse := rfl

theorem output (j : ℕ) (y : Vec) (i : Fin 3) :
 finalState j y (.bank (.quotient i))=(RedundantGridTable.encode (FrameMatrixData.quotient j y i)).reverse := rfl

theorem r0_output (j : ℕ) (y : Vec) : finalState j y r0Slot=(RedundantGridTable.encode (FrameMatrixData.r0 j y)).reverse := by
 simpa only [FrameMatrixData.quotient] using output j y 0

theorem r1_output (j : ℕ) (y : Vec) : finalState j y r1Slot=(RedundantGridTable.encode (FrameMatrixData.r1 j y)).reverse := by
 simpa only [FrameMatrixData.quotient] using output j y 1

theorem major_output (j : ℕ) (y : Vec) : finalState j y majorSlot=(RedundantGridTable.encode (FrameMatrixData.major j y)).reverse := by
 simpa only [FrameMatrixData.quotient] using output j y 2

theorem flag_output (j : ℕ) (y : Vec) : finalState j y flagSlot=[FrameMatrixData.south y] := rfl

theorem finalState_eq_updates (j : ℕ) (y : Vec) : finalState j y=
 Function.update (Function.update (Function.update (Function.update (fun _=>[]) r0Slot
  (RedundantGridTable.encode (FrameMatrixData.r0 j y)).reverse) r1Slot
  (RedundantGridTable.encode (FrameMatrixData.r1 j y)).reverse) majorSlot
  (RedundantGridTable.encode (FrameMatrixData.major j y)).reverse) flagSlot [FrameMatrixData.south y] := by
 funext k
 cases k with
 | bank r=>cases r with
   | quotient i=>fin_cases i <;> simp [finalState,state,r0Slot,r1Slot,majorSlot,flagSlot,FrameMatrixData.quotient]
   | _=>simp [finalState,state,r0Slot,r1Slot,majorSlot,flagSlot]
 | _=>simp [finalState,state,r0Slot,r1Slot,majorSlot,flagSlot]

theorem outside (j : ℕ) (y : Vec) (k : Slot) (h0:k≠r0Slot) (h1:k≠r1Slot)
 (hm:k≠majorSlot) (hf:k≠flagSlot) : finalState j y k=[] := by
 rw [finalState_eq_updates]
 simp [h0,h1,hm,hf]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameQuotients

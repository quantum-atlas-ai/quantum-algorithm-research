import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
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

/-! The original rho/delta/x/y carrier physically produces both original
spinors. Actual division supplies epsilon; actual copies preserve rho and
epsilon for the second frame. Both complete frames and both column extractions
belong to this one run. All sources and scratch are consumed before halting. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtSpinors
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open SchmidtSpinorData (Vec carrier epsilon frameInput frameMatrix frameWord columnWord)
inductive Bank where
 | raw | component (k : PaidMatrixPrefixInput.Bank) | vector (b : Bool) | literal | epsilon
 | rhoCopy | epsilonCopy | frameInput (b : Bool) | frame (b : Bool) | column (b : Bool) | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | front (k : PaidMatrixPrefixInput.Slot) | pack (k : PaidIndexedScoreInputPack.Slot)
 | copy (k : PaidWordCopy.Slot) | binary (k : PaidBinaryMachineCall.Slot)
 | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (qD qF qC : ℕ) where
 | front (l : PaidMatrixPrefixInput.Label) | vector (b : Bool) (l : PaidIndexedScoreInputPack.Label) | literal
 | divide (l : PaidBinaryMachineCall.Label qD) | copy (b : Bool) (l : PaidWordCopy.Label)
 | frameInput (b : Bool) (l : PaidIndexedScoreInputPack.Label) | frame (b : Bool) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qF)
 | column (b : Bool) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qC) | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (qD qF qC : ℕ) : Inhabited (Label qD qF qC) := ⟨.front default⟩
abbrev Local := PaidMatrixPrefixInput.Local × Symbol × PaidBinaryMachineCall.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qD qF qC : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qD qF qC) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SchmidtSpinorData.input
abbrev output := SchmidtSpinorData.output
abbrev rhoBank : Bank := .component (false,false,false)
abbrev deltaBank : Bank := .component (false,false,true)

def vectorBank : Bool→Fin 3→PaidMatrixPrefixInput.Bank
 | false,0=>(false,true,false) | false,1=>(false,true,true) | false,_=>(true,false,false)
 | true,0=>(true,false,true) | true,1=>(true,true,false) | true,_=>(true,true,true)
def rhoSource (b : Bool) : Bank := if b then .rhoCopy else rhoBank
def epsilonSource (b : Bool) : Bank := if b then .epsilonCopy else .epsilon
def packTarget (frame b : Bool) : Bank := if frame then rhoSource b else .component (vectorBank b 0)
def packPrecision (frame b : Bool) : Bank := if frame then epsilonSource b else .component (vectorBank b 1)
def packCoordinates (frame b : Bool) : Bank := if frame then .vector b else .component (vectorBank b 2)
def packOutput (frame b : Bool) : Bank := if frame then .frameInput b else .vector b

def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidMatrixPrefixInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getBinary (v : Local) := v.2.2.1
def putBinary (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getRaw (v : Local) := v.2.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def frontCode : PaidMatrixPrefixInput.Slot→Slot
 | .raw=>.bank .raw | .bank k=>.bank (.component k) | k=>.front k
def packCode (frame b : Bool) : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank (packTarget frame b) | .precision=>.bank (packPrecision frame b)
 | .coordinates=>.bank (packCoordinates frame b) | .output=>.bank (packOutput frame b) | k=>.pack k
def divisionCode : PaidBinaryMachineCall.Slot→Slot
 | .handoff .first=>.bank deltaBank | .handoff .second=>.bank .literal | .call .output=>.bank .epsilon | k=>.binary k
def copySource (b : Bool) : Bank := if b then .epsilon else rhoBank
def copyTarget (b : Bool) : Bank := if b then .epsilonCopy else .rhoCopy
def copyCode (b : Bool) : PaidWordCopy.Slot→Slot
 | .source=>.bank (copySource b) | .output=>.bank (copyTarget b) | k=>.copy k
def rawCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (.column false) | .second=>.bank (.column true) | .input=>.bank .output | k=>.handoff k

def program {qD qF qC : ℕ}
 (D : TM0.Machine Symbol (Fin (qD+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (C : TM0.Machine Symbol (Fin (qC+1))) :
 Label qD qF qC→TM2.Stmt (fun _ : Slot=>Bool) (Label qD qF qC) Local
 | .front l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt frontCode Label.front (.vector false default) getFront putFront (PaidMatrixPrefixInput.program l)
 | .vector b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode false b) (Label.vector b) (if b then .literal else .vector true default)
    getIO putIO (PaidIndexedScoreInputPack.program l)
 | .literal=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.bank .literal) (RedundantGridTable.encode (ofNat 2048)) (.goto (fun _=>.divide default))
 | .divide l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt divisionCode Label.divide (.copy false default) getBinary putBinary (PaidBinaryMachineCall.program D l)
 | .copy b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode b) (Label.copy b) (if b then .frameInput false default else .copy true default)
    getIO putIO (PaidWordCopy.program l)
 | .frameInput b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode true b) (Label.frameInput b) (if b then .frame false default else .frameInput true default)
    getIO putIO (PaidIndexedScoreInputPack.program l)
 | .frame b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode (.frameInput b) (.frame b)) (Label.frame b)
    (if b then .column false default else .frame true default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program F l)
 | .column b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode (.frame b) (.column b)) (Label.column b)
    (if b then .handoff default else .column true default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program C l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def coordinates (A : MatrixCodec.Matrix) : Store
 | .component k=>(RedundantGridTable.encode (PaidMatrixPrefixInput.bankValue A k)).reverse | _=>[]
def packed (T : Store) (frame b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T (packTarget frame b) [])
  (packPrecision frame b) []) (packCoordinates frame b) []) (packOutput frame b) word.reverse
def divided (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T deltaBank []) .literal []) .epsilon word.reverse
def copied (T : Store) (b : Bool) : Store := Function.update T (copyTarget b) (T (copySource b))
def rawResult (T : Store) (src dst : Bank) (word : Bits) : Store := Function.update (Function.update T src []) dst word.reverse
def handed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (.column false) []) (.column true) []) .output word.reverse

def initial {qD qF qC : ℕ} (rho delta : Frac) (x y : Vec) : Config qD qF qC := TM2.init rawSlot (input rho delta x y).reverse
def finalState (rho delta : Frac) (x y : Vec) : Slot→Bits := Function.update (fun _=>[]) outputSlot (output rho delta x y).reverse

def budget (rho delta : Frac) (x y : Vec) (tD tF tC : ℕ) :=
 PaidMatrixPrefixInput.budget (carrier rho delta x y) []+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (x 0)) (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 2)) []+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (y 0)) (RedundantGridTable.encode (y 1)) (RedundantGridTable.encode (y 2)) []+962+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode delta) (RedundantGridTable.encode (ofNat 2048)) tD+
 PaidWordCopy.budget (RedundantGridTable.encode rho)+PaidWordCopy.budget (RedundantGridTable.encode (epsilon delta))+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho) (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode x) []+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho) (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode y) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameInput rho delta x).length tF+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameInput rho delta y).length tF+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameWord rho delta x).length tC+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameWord rho delta y).length tC+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (columnWord (frameMatrix rho delta x)).reverse (columnWord (frameMatrix rho delta y)).reverse+1

theorem frameInput_eq (rho delta : Frac) (x : Vec) : frameInput rho delta x=
 RedundantGridTable.encode rho++(RedundantGridTable.encode (epsilon delta)++VectorNormRadiusData.encode x) := by
 simp only [SchmidtSpinorData.frameInput,OriginalFrameData.input,GaussianCodec.encode,List.append_assoc]

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qD qF qC : ℕ}
variable (D : TM0.Machine Symbol (Fin (qD+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (C : TM0.Machine Symbol (Fin (qC+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qD qF qC) (ret : Label qD qF qC)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program D F C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program D F C) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc



private theorem frontCode_inj : Function.Injective frontCode := by intro a b h;cases a <;> cases b <;> simp_all [frontCode]
private theorem packCode_inj (frame b : Bool) : Function.Injective (packCode frame b) := by cases frame <;> cases b <;> decide
private theorem divisionCode_inj : Function.Injective divisionCode := by
 intro a b h;cases a <;> cases b <;> rename_i a b <;> cases a <;> cases b <;> simp_all [divisionCode,deltaBank]
private theorem copyCode_inj (b : Bool) : Function.Injective (copyCode b) := by cases b <;> decide
private theorem rawCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (rawCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [rawCode]
private theorem handoffCode_inj : Function.Injective handoffCode := by decide

private theorem front_call (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) (TM2.init rawSlot (MatrixCodec.encode A).reverse)
 ⟨some (.vector false default),default,state (coordinates A)⟩ (PaidMatrixPrefixInput.budget A []) := by
 have hi:(TM2.init rawSlot (MatrixCodec.encode A).reverse : Config qD qF qC)=
 ⟨some (.front default),default,state (Function.update (fun _=>[]) .raw (MatrixCodec.encode A).reverse)⟩:=by
  unfold TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift D F C frontCode frontCode_inj Label.front (.vector false default) getFront putFront
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidMatrixPrefixInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidMatrixPrefixInput.source_exec A []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,frontCode,PaidMatrixPrefixInput.input,List.append_nil]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;> first | rfl | exact (hk .raw rfl).elim | exact (hk (.bank _) rfl).elim
   | _=>rfl

private theorem pack_call (frame b : Bool) (labels : PaidIndexedScoreInputPack.Label→Label qD qF qC) (ret : Label qD qF qC)
 (hcode:∀l,program D F C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode frame b) labels ret getIO putIO (PaidIndexedScoreInputPack.program l))
 (T : Store) (target precision coords word : Bits)
 (ht:T (packTarget frame b)=target.reverse) (hp:T (packPrecision frame b)=precision.reverse)
 (hc:T (packCoordinates frame b)=coords.reverse) (ho:T (packOutput frame b)=[])
 (hw:word=target++(precision++coords)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (packed T frame b word)⟩ (PaidIndexedScoreInputPack.budget target precision coords []) := by
 rw [hw]
 refine lift D F C (packCode frame b) (packCode_inj frame b) labels ret getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program hcode
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec target precision coords []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,ht,hp,hc,ho]
 · intro k;cases frame <;> cases b <;> cases k <;> simp [state,packCode,packed,packTarget,packPrecision,packCoordinates,packOutput,
    rhoSource,epsilonSource,vectorBank,rhoBank,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
 · intro k hk;cases k with
   | bank r=>
     have ht:r≠packTarget frame b:=by intro he;apply hk .target;subst r;rfl
     have hp:r≠packPrecision frame b:=by intro he;apply hk .precision;subst r;rfl
     have hc:r≠packCoordinates frame b:=by intro he;apply hk .coordinates;subst r;rfl
     have ho:r≠packOutput frame b:=by intro he;apply hk .output;subst r;rfl
     simp [state,packed,ht,hp,hc,ho]
   | _=>rfl

private theorem literal_call (T : Store) (h:T .literal=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some .literal,default,state T⟩
 ⟨some (.divide default),default,state (Function.update T .literal (RedundantGridTable.encode (ofNat 2048)).reverse)⟩ 962 := by
 refine ⟨1,?_,?_⟩
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one];simp only [TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
   congr 2;funext k;cases k <;> simp [state,Function.update_apply,h]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,state,h,
    RedundantGridTable.encode,ofNat,natBits_length]
   norm_num [show (2048:ℕ).bits.length=12 from rfl]

private theorem divide_call (T : Store) (left right word : Bits) (time space : ℕ)
 (hl:T deltaBank=left.reverse) (hr:T .literal=right.reverse) (ho:T .epsilon=[])
 (h:Runs D (left++right) word time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (.divide default),default,state T⟩
 ⟨some (.copy false default),default,state (divided T word)⟩ (PaidBinaryMachineCall.budget left right time) := by
 refine lift D F C divisionCode divisionCode_inj Label.divide (.copy false default) getBinary putBinary
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (PaidBinaryMachineCall.program D) (fun _=>rfl)
  default _ _ _ _ default default _ (PaidBinaryMachineCall.source_exec D left right word time space h) ?_ ?_ ?_
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,divisionCode,PaidBinaryMachineCall.state,hl,hr]
   | call k=>cases k <;> simp [state,divisionCode,PaidBinaryMachineCall.state,ho]
 · intro k;cases k with
   | handoff k=>cases k <;> simp [state,divisionCode,divided,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state,deltaBank]
   | call k=>cases k <;> simp [state,divisionCode,divided,PaidBinaryMachineCall.finalState,PaidBinaryMachineCall.state,deltaBank]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠deltaBank:=by intro he;apply hk (.handoff .first);subst r;rfl
     have hr:r≠.literal:=by intro he;apply hk (.handoff .second);subst r;rfl
     have ho:r≠.epsilon:=by intro he;apply hk (.call .output);subst r;rfl
     simp [state,divided,hl,hr,ho]
   | _=>rfl

private theorem copy_call (b : Bool) (T : Store) (word : Bits) (hs:T (copySource b)=word.reverse) (ho:T (copyTarget b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (.copy b default),default,state T⟩
 ⟨some (if b then .frameInput false default else .copy true default),default,state (copied T b)⟩ (PaidWordCopy.budget word) := by
 refine lift D F C (copyCode b) (copyCode_inj b) (Label.copy b) _ getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k
   cases b <;> simp only [copySource,Bool.false_eq_true,↓reduceIte] at hs <;> cases k <;>
    simp [state,copyCode,copied,copySource,copyTarget,PaidWordCopy.finalState,PaidWordCopy.state,hs]
 · intro k hk;cases k with
   | bank r=>
     have ho:r≠copyTarget b:=by intro he;apply hk .output;subst r;rfl
     simp [state,copied,ho]
   | _=>rfl

private theorem raw_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q→Label qD qF qC) (ret : Label qD qF qC)
 (hcode:∀l,program D F C (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (word out : Bits) (time space : ℕ) (hs:T src=word.reverse) (ho:T dst=[])
 (h:Runs M word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (rawResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift D F C (rawCode src dst) (rawCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,ho]
 · intro k;cases k <;> simp [state,rawCode,rawResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank b=>
     have hs:b≠src:=by intro he;apply hk .raw;subst b;rfl
     have ho:b≠dst:=by intro he;apply hk .output;subst b;rfl
     simp [state,rawResult,hs,ho]
   | _=>rfl

private theorem handoff_call (T : Store) (left right word : Bits)
 (hl:T (.column false)=left.reverse) (hr:T (.column true)=right.reverse) (ho:T .output=[])
 (hw:word=left++right) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some (.handoff default),default,state T⟩
 ⟨some .done,default,state (handed T word)⟩ (PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse) := by
 rw [hw]
 refine lift D F C handoffCode handoffCode_inj Label.handoff .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases k <;> simp [state,handoffCode,handed,PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠.column false:=by intro he;apply hk .first;subst r;rfl
     have hr:r≠.column true:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠.output:=by intro he;apply hk .input;subst r;rfl
     simp [state,handed,hl,hr,ho]
   | _=>rfl

private theorem terminal_ledger (rho delta : Frac) (x y : Vec) (eps fx fy ax ay cx cy out : Bits) :
 let T0:=coordinates (carrier rho delta x y)
 let T1:=packed T0 false false (VectorNormRadiusData.encode x)
 let T2:=packed T1 false true (VectorNormRadiusData.encode y)
 let T3:=Function.update T2 .literal (RedundantGridTable.encode (ofNat 2048)).reverse
 let T4:=divided T3 eps
 let T5:=copied T4 false
 let T6:=copied T5 true
 let T7:=packed T6 true false fx
 let T8:=packed T7 true true fy
 let T9:=rawResult T8 (.frameInput false) (.frame false) ax
 let T10:=rawResult T9 (.frameInput true) (.frame true) ay
 let T11:=rawResult T10 (.frame false) (.column false) cx
 let T12:=rawResult T11 (.frame true) (.column true) cy
 let T13:=handed T12 out
 state T13=Function.update (fun _=>[]) outputSlot out.reverse := by
 dsimp only
 funext k
 cases k with
 | bank b=>cases b with
   | component k=>rcases k with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> rfl
   | vector b=>cases b <;> rfl
   | frameInput b=>cases b <;> rfl
   | frame b=>cases b <;> rfl
   | column b=>cases b <;> rfl
   | _=>rfl
 | _=>rfl

/-- Five actual child runs, from three fixed machines, are invoked on the
physically produced epsilon/frame/column words within this same execution. -/
theorem source_exec (rho delta : Frac) (x y : Vec) (tD sD tF sF tC sC : ℕ)
 (hDiv:Runs D (RedundantGridTable.encode delta++RedundantGridTable.encode (ofNat 2048)) (RedundantGridTable.encode (epsilon delta)) tD sD)
 (hFrameX:Runs F (frameInput rho delta x) (frameWord rho delta x) tF sF)
 (hFrameY:Runs F (frameInput rho delta y) (frameWord rho delta y) tF sF)
 (hColX:Runs C (frameWord rho delta x) (columnWord (frameMatrix rho delta x)) tC sC)
 (hColY:Runs C (frameWord rho delta y) (columnWord (frameMatrix rho delta y)) tC sC) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) (initial rho delta x y) ⟨none,default,finalState rho delta x y⟩ (budget rho delta x y tD tF tC) := by
 let T0:=coordinates (carrier rho delta x y)
 let T1:=packed T0 false false (VectorNormRadiusData.encode x)
 let T2:=packed T1 false true (VectorNormRadiusData.encode y)
 let T3:=Function.update T2 .literal (RedundantGridTable.encode (ofNat 2048)).reverse
 let T4:=divided T3 (RedundantGridTable.encode (epsilon delta))
 let T5:=copied T4 false
 let T6:=copied T5 true
 let T7:=packed T6 true false (frameInput rho delta x)
 let T8:=packed T7 true true (frameInput rho delta y)
 let T9:=rawResult T8 (.frameInput false) (.frame false) (frameWord rho delta x)
 let T10:=rawResult T9 (.frameInput true) (.frame true) (frameWord rho delta y)
 let T11:=rawResult T10 (.frame false) (.column false) (columnWord (frameMatrix rho delta x))
 let T12:=rawResult T11 (.frame true) (.column true) (columnWord (frameMatrix rho delta y))
 let T13:=handed T12 (output rho delta x y)
 have e0:=front_call D F C (carrier rho delta x y)
 have e1:=pack_call D F C false false (Label.vector false) (.vector true default) (fun _=>rfl)
  T0 (RedundantGridTable.encode (x 0)) (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 2)) (VectorNormRadiusData.encode x)
  rfl rfl rfl rfl rfl
 have e2:=pack_call D F C false true (Label.vector true) .literal (fun _=>rfl)
  T1 (RedundantGridTable.encode (y 0)) (RedundantGridTable.encode (y 1)) (RedundantGridTable.encode (y 2)) (VectorNormRadiusData.encode y)
  rfl rfl rfl rfl rfl
 have e3:=literal_call D F C T2 rfl
 have e4:=divide_call D F C T3 (RedundantGridTable.encode delta) (RedundantGridTable.encode (ofNat 2048))
  (RedundantGridTable.encode (epsilon delta)) tD sD rfl rfl rfl hDiv
 have e5:=copy_call D F C false T4 (RedundantGridTable.encode rho) rfl rfl
 have e6:=copy_call D F C true T5 (RedundantGridTable.encode (epsilon delta)) rfl rfl
 have e7:=pack_call D F C true false (Label.frameInput false) (.frameInput true default) (fun _=>rfl)
  T6 (RedundantGridTable.encode rho) (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode x) (frameInput rho delta x)
  rfl rfl rfl rfl (frameInput_eq rho delta x)
 have e8:=pack_call D F C true true (Label.frameInput true) (.frame false default) (fun _=>rfl)
  T7 (RedundantGridTable.encode rho) (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode y) (frameInput rho delta y)
  rfl rfl rfl rfl (frameInput_eq rho delta y)
 have e9:=raw_call D F C F (.frameInput false) (.frame false) (by decide) (Label.frame false) (.frame true default) (fun _=>rfl)
  T8 (frameInput rho delta x) (frameWord rho delta x) tF sF rfl rfl hFrameX
 have e10:=raw_call D F C F (.frameInput true) (.frame true) (by decide) (Label.frame true) (.column false default) (fun _=>rfl)
  T9 (frameInput rho delta y) (frameWord rho delta y) tF sF rfl rfl hFrameY
 have e11:=raw_call D F C C (.frame false) (.column false) (by decide) (Label.column false) (.column true default) (fun _=>rfl)
  T10 (frameWord rho delta x) (columnWord (frameMatrix rho delta x)) tC sC rfl rfl hColX
 have e12:=raw_call D F C C (.frame true) (.column true) (by decide) (Label.column true) (.handoff default) (fun _=>rfl)
  T11 (frameWord rho delta y) (columnWord (frameMatrix rho delta y)) tC sC rfl rfl hColY
 have e13:=handoff_call D F C T12 (columnWord (frameMatrix rho delta x)) (columnWord (frameMatrix rho delta y)) (output rho delta x y)
  rfl rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D F C) ⟨some .done,default,state T13⟩ ⟨none,default,state T13⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11).trans e12).trans e13).trans ed
 have hf:state T13=finalState rho delta x y:=terminal_ledger rho delta x y
  (RedundantGridTable.encode (epsilon delta)) (frameInput rho delta x) (frameInput rho delta y)
  (frameWord rho delta x) (frameWord rho delta y) (columnWord (frameMatrix rho delta x)) (columnWord (frameMatrix rho delta y)) (output rho delta x y)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 omega

theorem output_only (rho delta : Frac) (x y : Vec) : finalState rho delta x y outputSlot=(output rho delta x y).reverse:=by simp [finalState]
theorem outside (rho delta : Frac) (x y : Vec) (k : Slot) (h:k≠outputSlot) : finalState rho delta x y k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtSpinors

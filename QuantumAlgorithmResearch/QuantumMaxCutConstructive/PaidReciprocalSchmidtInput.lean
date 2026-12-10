import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Original reciprocal-accuracy/count/rho/two-vector input physically produces the
original Schmidt matrix and the same computed Pell index. The index is copied
before precision production; rho and all vector bytes come from the actual
input prefix/tail. No index, precision, frame input or matrix bank is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalSchmidtInput
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open SchmidtReciprocalData (Vec index precision matrixInput matrixWord selectorInput)
inductive Bank where
 | raw | parameter | flag | tail | rho | firstVector | reader | rest | vector
 | index | deltaInput | delta | matrixInput | matrix | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | parity (k : PaidPellPrecisionParity.Slot) | prefix (k : PaidGaussianInput.Slot)
 | copy (k : PaidWordCopy.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (k : PaidIndexedScoreInputPack.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (qI qD qF : ℕ) where
 | parity (l : PaidPellPrecisionParity.Label) | discard | prefix (l : PaidGaussianInput.Label)
 | transfer (l : Fin 1) | vectorHandoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | index (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qI) | copy (l : PaidWordCopy.Label)
 | delta (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qD) | pack (l : PaidIndexedScoreInputPack.Label)
 | frame (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qF) | finish (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (qI qD qF : ℕ) : Inhabited (Label qI qD qF) := ⟨.parity default⟩
abbrev Local := PaidPellPrecisionParity.Local × PaidGaussianInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qI qD qF : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qI qD qF) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SchmidtReciprocalData.input
abbrev output := SchmidtReciprocalData.selectorInput

def body (rho : Frac) (x y : Vec) := RedundantGridTable.encode rho++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)
def restWord (x y : Vec) := RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2)++VectorNormRadiusData.encode y
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getParity (v : Local) := v.1
def putParity (v : Local) (w : PaidPellPrecisionParity.Local) : Local := (w,v.2)
def getPrefix (v : Local) := v.2.1
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w,v.2.2.2)
def getRaw (v : Local) := v.2.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def parityCode : PaidPellPrecisionParity.Slot→Slot
 | .raw=>.bank .raw | .precision=>.bank .parameter | .parity=>.bank .flag | .tail=>.bank .tail | k=>.parity k
def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .tail | .reader=>.bank .reader | .real=>.bank .rho | .imag=>.bank .firstVector | k=>.prefix k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .rest
def rawCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.bank .index | .output=>.bank .deltaInput | k=>.copy k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .rho | .precision=>.bank .delta | .coordinates=>.bank .vector
 | .output=>.bank .matrixInput | k=>.pack k
def handFirst (b : Bool) : Bank := if b then .matrix else .firstVector
def handSecond (b : Bool) : Bank := if b then .index else .rest
def handOutput (b : Bool) : Bank := if b then .output else .vector
def handoffCode (b : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (handFirst b) | .second=>.bank (handSecond b) | .input=>.bank (handOutput b) | k=>.handoff k

def program {qI qD qF : ℕ}
 (I : TM0.Machine Symbol (Fin (qI+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1))) :
 Label qI qD qF→TM2.Stmt (fun _ : Slot=>Bool) (Label qI qD qF) Local
 | .parity l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt parityCode Label.parity .discard getParity putParity (PaidPellPrecisionParity.program l)
 | .discard=>.pop (.bank .flag) putIO (.load (fun v=>putIO v default) (.goto (fun _=>.prefix default)))
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.vectorHandoff default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .vectorHandoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode false) Label.vectorHandoff (.index default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .index l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .parameter .index) Label.index (.copy default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program I l)
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.delta default) getIO putIO (PaidWordCopy.program l)
 | .delta l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .deltaInput .delta) Label.delta (.pack default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.frame default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .frame l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .matrixInput .matrix) Label.frame (.finish default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program F l)
 | .finish l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode true) Label.finish .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def paritied (N : ℕ) (word : Bits) : Store
 | .parameter=>(natBits N).reverse | .flag=>[decide (Even N)] | .tail=>word.reverse | _=>[]
def prefixResult (T : Store) (z : RedundantCayley.Gaussian) (tail : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .tail []) .reader tail)
 .rho (RedundantGridTable.encode z.1).reverse) .firstVector (RedundantGridTable.encode z.2).reverse
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .rest (T .reader).reverse
def handed (T : Store) (b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (handFirst b) []) (handSecond b) []) (handOutput b) word.reverse
def rawResult (T : Store) (src dst : Bank) (word : Bits) : Store := Function.update (Function.update T src []) dst word.reverse
def copied (T : Store) : Store := Function.update T .deltaInput (T .index)
def packed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .rho []) .delta []) .vector []) .matrixInput word.reverse

def initial {qI qD qF : ℕ} (N : ℕ) (rho : Frac) (x y : Vec) : Config qI qD qF := TM2.init rawSlot (input N rho x y).reverse
def finalState (N : ℕ) (rho : Frac) (x y : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output N rho x y).reverse

def budget (N : ℕ) (rho : Frac) (x y : Vec) (tI tD tF : ℕ) :=
 PaidPellPrecisionParity.budget N (body rho x y)+20+
 GaussianPrefixInput.budget (rho,x 0) (restWord x y)+20*(1+(restWord x y).length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (x 0)).reverse (restWord x y).reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length tI+PaidWordCopy.budget (natBits (index N))+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (index N)).length tD+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho) (RedundantGridTable.encode (precision N)) ((VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (matrixInput N rho x y).length tF+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (matrixWord N rho x y).reverse (natBits (index N)).reverse+1

theorem body_eq (rho : Frac) (x y : Vec) : body rho x y=GaussianCodec.encode (rho,x 0)++restWord x y := by
 simp only [body,GaussianCodec.encode,restWord,VectorNormRadiusData.encode,List.append_assoc]
theorem vector_eq (x y : Vec) : (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)=RedundantGridTable.encode (x 0)++restWord x y := by
 simp only [restWord,VectorNormRadiusData.encode,List.append_assoc]
theorem matrixInput_eq (N : ℕ) (rho : Frac) (x y : Vec) : matrixInput N rho x y=
 RedundantGridTable.encode rho++(RedundantGridTable.encode (precision N)++(VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) := by
 change SchmidtSpinorData.input rho (precision N) x y = _
 rw [SchmidtSpinorData.input_eq]
 simp only [GaussianCodec.encode,List.append_assoc]

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qI qD qF : ℕ}
variable (I : TM0.Machine Symbol (Fin (qI+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (F : TM0.Machine Symbol (Fin (qF+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qI qD qF) (ret : Label qI qD qF)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program I D F (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program I D F) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc



private theorem parityCode_inj : Function.Injective parityCode := by intro a b h;cases a <;> cases b <;> simp_all [parityCode]
private theorem prefixCode_inj : Function.Injective prefixCode := by intro a b h;cases a <;> cases b <;> simp_all [prefixCode]
private theorem transferCode_inj : Function.Injective transferCode := by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem rawCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (rawCode src dst) := by intro a b he;cases a <;> cases b <;> simp_all [rawCode]
private theorem copyCode_inj : Function.Injective copyCode := by decide
private theorem packCode_inj : Function.Injective packCode := by decide
private theorem handoffCode_inj (b : Bool) : Function.Injective (handoffCode b) := by cases b <;> decide

private theorem parity_call (N : ℕ) (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) (TM2.init rawSlot (natBits N++word).reverse)
 ⟨some .discard,default,state (paritied N word)⟩ (PaidPellPrecisionParity.budget N word) := by
 have hi:(TM2.init rawSlot (natBits N++word).reverse : Config qI qD qF)=
 ⟨some (.parity default),default,state (Function.update (fun _=>[]) .raw (natBits N++word).reverse)⟩:=by
  unfold TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift I D F parityCode parityCode_inj Label.parity .discard getParity putParity
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidPellPrecisionParity.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidPellPrecisionParity.source_exec N word) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank b=>cases b <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .precision rfl).elim | exact (hk .parity rfl).elim | exact (hk .tail rfl).elim
   | _=>rfl

private theorem discard_call (T : Store) (b : Bool) (h:T .flag=[b]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some .discard,default,state T⟩
 ⟨some (.prefix default),default,state (Function.update T .flag [])⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,h]
   constructor
   · rfl
   · funext k;cases k <;> simp [state,Function.update_apply]
 · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,putIO,h]

private theorem prefix_call (T : Store) (z : RedundantCayley.Gaussian) (tail : Bits)
 (ht:T .tail=(GaussianCodec.encode z++tail).reverse) (hr:T .reader=[]) (h0:T .rho=[]) (h1:T .firstVector=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (.prefix default),default,state T⟩
 ⟨some (.transfer 0),default,state (prefixResult T z tail)⟩ (GaussianPrefixInput.budget z tail) := by
 refine lift I D F prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (GaussianPrefixInput.source_exec z tail) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,prefixCode,GaussianPrefixInput.input,ht,hr,h0,h1]
 · intro k;cases k <;> simp [state,prefixCode,prefixResult,GaussianPrefixInput.finalState,PaidGaussianInput.state]
 · intro k hk;cases k with
   | bank b=>
     have ht:b≠.tail:=by intro he;apply hk .raw;subst b;rfl
     have hr:b≠.reader:=by intro he;apply hk .reader;subst b;rfl
     have h0:b≠.rho:=by intro he;apply hk .real;subst b;rfl
     have h1:b≠.firstVector:=by intro he;apply hk .imag;subst b;rfl
     simp [state,prefixResult,ht,hr,h0,h1]
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .rest=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (.transfer 0),default,state T⟩
 ⟨some (.vectorHandoff default),default,state (transferred T)⟩ (20*(1+word.length)^2) := by
 have hrun:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hclock:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hrun hclock
 refine lift I D F transferCode transferCode_inj Label.transfer (.vectorHandoff default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ 0 none _ ⟨word.length+1,hrun,hclock.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.reader:=by intro h;apply hk 0;subst b;rfl
     have he:b≠.rest:=by intro h;apply hk 1;subst b;rfl
     simp [state,transferred,hr,he]
   | _=>rfl

private theorem handoff_call (b : Bool) (labels : PaidFractionMultiplicationAdditionHandoff.Label→Label qI qD qF)
 (ret : Label qI qD qF)
 (hcode:∀l,program I D F (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode b) labels ret getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l))
 (T : Store) (left right : Bits) (hl:T (handFirst b)=left.reverse) (hr:T (handSecond b)=right.reverse) (ho:T (handOutput b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (handed T b (left++right))⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse) := by
 refine lift I D F (handoffCode b) (handoffCode_inj b) labels ret getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program hcode
  default _ _ _ _ default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases b <;> cases k <;> simp [state,handoffCode,handed,handFirst,handSecond,handOutput,
    PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have hl:r≠handFirst b:=by intro he;apply hk .first;subst r;rfl
     have hr:r≠handSecond b:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠handOutput b:=by intro he;apply hk .input;subst r;rfl
     simp [state,handed,hl,hr,ho]
   | _=>rfl

private theorem raw_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q→Label qI qD qF) (ret : Label qI qD qF)
 (hcode:∀l,program I D F (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (word out : Bits) (time space : ℕ) (hs:T src=word.reverse) (ho:T dst=[])
 (h:Runs M word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (rawResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift I D F (rawCode src dst) (rawCode_inj src dst hne) labels ret getRaw putRaw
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

private theorem copy_call (T : Store) (word : Bits) (hs:T .index=word.reverse) (ho:T .deltaInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (.copy default),default,state T⟩
 ⟨some (.delta default),default,state (copied T)⟩ (PaidWordCopy.budget word) := by
 refine lift I D F copyCode copyCode_inj Label.copy (.delta default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k;cases k <;> simp [state,copyCode,copied,PaidWordCopy.finalState,PaidWordCopy.state,hs]
 · intro k hk;cases k with
   | bank b=>
     have ho:b≠.deltaInput:=by intro he;apply hk .output;subst b;rfl
     simp [state,copied,ho]
   | _=>rfl

private theorem pack_call (T : Store) (rho delta vector : Bits)
 (hr:T .rho=rho.reverse) (hd:T .delta=delta.reverse) (hv:T .vector=vector.reverse) (he:T .matrixInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (.pack default),default,state T⟩
 ⟨some (.frame default),default,state (packed T (rho++(delta++vector)))⟩
 (PaidIndexedScoreInputPack.budget rho delta vector []) := by
 refine lift I D F packCode packCode_inj Label.pack (.frame default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec rho delta vector []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hr,hd,hv,he]
 · intro k;cases k <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.rho:=by intro h;apply hk .target;subst b;rfl
     have hd:b≠.delta:=by intro h;apply hk .precision;subst b;rfl
     have hv:b≠.vector:=by intro h;apply hk .coordinates;subst b;rfl
     have he:b≠.matrixInput:=by intro h;apply hk .output;subst b;rfl
     simp [state,packed,hr,hd,hv,he]
   | _=>rfl

private theorem pack_word_call (T : Store) (rho delta vector word : Bits)
 (hr:T .rho=rho.reverse) (hd:T .delta=delta.reverse) (hv:T .vector=vector.reverse) (he:T .matrixInput=[])
 (hw:word=rho++(delta++vector)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some (.pack default),default,state T⟩
 ⟨some (.frame default),default,state (packed T word)⟩ (PaidIndexedScoreInputPack.budget rho delta vector []) := by
 rw [hw]
 exact pack_call I D F T rho delta vector hr hd hv he

private theorem terminal_ledger (N : ℕ) (rho : Frac) (x y : Vec)
 (idx delta frame matrix out : Bits) :
 let T0:=paritied N (body rho x y)
 let T1:=Function.update T0 .flag []
 let T2:=prefixResult T1 (rho,x 0) (restWord x y)
 let T3:=transferred T2
 let T4:=handed T3 false ((VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
 let T5:=rawResult T4 .parameter .index idx
 let T6:=copied T5
 let T7:=rawResult T6 .deltaInput .delta delta
 let T8:=packed T7 frame
 let T9:=rawResult T8 .matrixInput .matrix matrix
 let T10:=handed T9 true out
 state T10=Function.update (fun _=>[]) outputSlot out.reverse := by
 dsimp only
 funext k
 cases k with
 | bank b=>cases b <;> rfl
 | _=>rfl

set_option maxHeartbeats 1500000 in
/-- The three fixed child contracts are consumed on their physically produced
inputs. Index retention is a real copy, not an extra host-supplied field. -/
theorem source_exec (N : ℕ) (rho : Frac) (x y : Vec) (tI sI tD sD tF sF : ℕ)
 (hI:Runs I (natBits N) (natBits (index N)) tI sI)
 (hD:Runs D (natBits (index N)) (RedundantGridTable.encode (precision N)) tD sD)
 (hF:Runs F (matrixInput N rho x y) (matrixWord N rho x y) tF sF) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) (initial N rho x y) ⟨none,default,finalState N rho x y⟩ (budget N rho x y tI tD tF) := by
 let T0:=paritied N (body rho x y)
 let T1:=Function.update T0 .flag []
 let T2:=prefixResult T1 (rho,x 0) (restWord x y)
 let T3:=transferred T2
 let T4:=handed T3 false ((VectorNormRadiusData.encode x++VectorNormRadiusData.encode y))
 let T5:=rawResult T4 .parameter .index (natBits (index N))
 let T6:=copied T5
 let T7:=rawResult T6 .deltaInput .delta (RedundantGridTable.encode (precision N))
 let T8:=packed T7 (matrixInput N rho x y)
 let T9:=rawResult T8 .matrixInput .matrix (matrixWord N rho x y)
 let T10:=handed T9 true (selectorInput N rho x y)
 have e0:=parity_call I D F N (body rho x y)
 have e1:=discard_call I D F T0 (decide (Even N)) rfl
 have e2:=prefix_call I D F T1 (rho,x 0) (restWord x y) (by
   change (body rho x y).reverse=_;rw [body_eq]) rfl rfl rfl
 have e3:=transfer_call I D F T2 (restWord x y) rfl rfl
 have e4 := handoff_call I D F false Label.vectorHandoff (.index default) (fun _=>rfl)
  T3 (RedundantGridTable.encode (x 0)) (restWord x y) rfl rfl rfl
 have hT4 : handed T3 false (RedundantGridTable.encode (x 0)++restWord x y)=T4 := by
  dsimp only [T4]
  rw [vector_eq x y]
 rw [hT4] at e4
 have e5:=raw_call I D F I .parameter .index (by decide) Label.index (.copy default) (fun _=>rfl)
  T4 (natBits N) (natBits (index N)) tI sI rfl rfl hI
 have e6:=copy_call I D F T5 (natBits (index N)) rfl rfl
 have e7:=raw_call I D F D .deltaInput .delta (by decide) Label.delta (.pack default) (fun _=>rfl)
  T6 (natBits (index N)) (RedundantGridTable.encode (precision N)) tD sD rfl rfl hD
 have e8:=pack_word_call I D F T7 (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (precision N)) ((VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) (matrixInput N rho x y)
  rfl rfl rfl rfl (matrixInput_eq N rho x y)
 have e9:=raw_call I D F F .matrixInput .matrix (by decide) Label.frame (.finish default) (fun _=>rfl)
  T8 (matrixInput N rho x y) (matrixWord N rho x y) tF sF rfl rfl hF
 have e10:=handoff_call I D F true Label.finish .done (fun _=>rfl)
  T9 (matrixWord N rho x y) (natBits (index N)) rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program I D F) ⟨some .done,default,state T10⟩ ⟨none,default,state T10⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans ed
 have hf:state T10=finalState N rho x y:=terminal_ledger N rho x y
  (natBits (index N)) (RedundantGridTable.encode (precision N)) (matrixInput N rho x y)
  (matrixWord N rho x y) (selectorInput N rho x y)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 omega

theorem output_only (N : ℕ) (rho : Frac) (x y : Vec) :
 finalState N rho x y outputSlot=(selectorInput N rho x y).reverse:=by simp [finalState,outputSlot]
theorem outside (N : ℕ) (rho : Frac) (x y : Vec) (k : Slot) (h:k≠outputSlot) : finalState N rho x y k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalSchmidtInput

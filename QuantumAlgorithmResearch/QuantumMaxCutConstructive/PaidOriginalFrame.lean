import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Original rho/delta/vector input physically prepares the original fuel and
vector for the existing frame machine. Eight actual prefix fields are read;
the untouched forward vector tail is transferred and copied. Actual norm/radius,
second-component and fuel machines supply every intermediate word. Packing
and the final handoff consume the retained fields; no host split or precision
count is supplied. The final frame execution is a later ordinary TM0 compose. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidOriginalFrame
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open VectorNormRadiusData (Vec)
inductive Bank where
 | raw | rho | delta | reader | vector | normInput | pair | radius | fuelInput | count | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (r : Bank) | prefix (k : PaidGaussianInput.Slot)
 | copy (k : PaidWordCopy.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | pack (k : PaidIndexedScoreInputPack.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (qN qS qU : ℕ) where
 | prefix (l : PaidGaussianInput.Label) | transfer (l : Fin 1) | copy (l : PaidWordCopy.Label)
 | norm (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qN) | second (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qS)
 | pack (l : PaidIndexedScoreInputPack.Label) | fuel (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qU)
 | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (qN qS qU : ℕ) : Inhabited (Label qN qS qU) := ⟨.prefix default⟩
abbrev Local := PaidGaussianInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qN qS qU : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qN qS qU) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output

def state (T : Store) : Slot→Bits | .bank r=>T r | _=>[]
def getPrefix (v : Local) := v.1
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank .rho | .imag=>.bank .delta | k=>.prefix k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .vector
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.bank .vector | .output=>.bank .normInput | k=>.copy k
def rawCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .rho | .precision=>.bank .radius | .coordinates=>.bank .delta
 | .output=>.bank .fuelInput | k=>.pack k
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank .count | .second=>.bank .vector | .input=>.bank .output | k=>.handoff k

def program {qN qS qU : ℕ}
 (N : TM0.Machine Symbol (Fin (qN+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (U : TM0.Machine Symbol (Fin (qU+1))) :
 Label qN qS qU→TM2.Stmt (fun _ : Slot=>Bool) (Label qN qS qU) Local
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.copy default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.norm default) getIO putIO (PaidWordCopy.program l)
 | .norm l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .normInput .pair) Label.norm (.second default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program N l)
 | .second l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .pair .radius) Label.second (.pack default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program S l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.fuel default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .fuel l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .fuelInput .count) Label.fuel (.handoff default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program U l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def prefixed (rho delta : Frac) (x : Vec) : Store
 | .rho=>(RedundantGridTable.encode rho).reverse | .delta=>(RedundantGridTable.encode delta).reverse
 | .reader=>VectorNormRadiusData.encode x | _=>[]
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .vector (T .reader).reverse
def copied (T : Store) : Store := Function.update T .normInput (T .vector)
def rawResult (T : Store) (src dst : Bank) (word : Bits) : Store := Function.update (Function.update T src []) dst word.reverse
def packed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .rho []) .radius []) .delta []) .fuelInput word.reverse
def handed (T : Store) (word : Bits) : Store := Function.update (Function.update (Function.update T .count []) .vector []) .output word.reverse

def input := OriginalFrameData.input
def initial {qN qS qU : ℕ} (rho delta : Frac) (x : Vec) : Config qN qS qU := TM2.init rawSlot (input rho delta x).reverse
def finalState (rho delta : Frac) (x : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (OriginalFrameData.frameInput rho delta x).reverse

def budget (rho delta : Frac) (x : Vec) (tN tS tU : ℕ) :=
 10000*(1+(input rho delta x).length)^2+20*(1+(VectorNormRadiusData.encode x).length)^2+
 PaidWordCopy.budget (VectorNormRadiusData.encode x)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (VectorNormRadiusData.encode x).length tN+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (VectorNormRadiusData.output x).length tS+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) (RedundantGridTable.encode delta) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (OriginalFrameData.fuelInput rho delta x).length tU+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (OriginalFrameData.count rho delta x)).reverse
  (VectorNormRadiusData.encode x).reverse+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qN qS qU : ℕ}
variable (N : TM0.Machine Symbol (Fin (qN+1))) (S : TM0.Machine Symbol (Fin (qS+1)))
 (U : TM0.Machine Symbol (Fin (qU+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qN qS qU) (ret : Label qN qS qU)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program N S U (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program N S U) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc



private theorem prefixCode_inj : Function.Injective prefixCode := by
 intro a b h;cases a <;> cases b <;> simp_all [prefixCode]
private theorem transferCode_inj : Function.Injective transferCode := by decide
private theorem copyCode_inj : Function.Injective copyCode := by decide
private theorem rawCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (rawCode src dst) := by
 intro a b he;cases a <;> cases b <;> simp_all [rawCode]
private theorem packCode_inj : Function.Injective packCode := by decide
private theorem handoffCode_inj : Function.Injective handoffCode := by decide

private theorem prefix_call (rho delta : Frac) (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) (initial rho delta x)
  ⟨some (.transfer 0),default,state (prefixed rho delta x)⟩ (10000*(1+(input rho delta x).length)^2) := by
 refine lift N S U prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  default _ _ _ _ default default _ (GaussianPrefixInput.source_exec (rho,delta) (VectorNormRadiusData.encode x)) ?_ ?_ ?_
 · intro k;cases k <;> simp [rawSlot,prefixCode,GaussianPrefixInput.rawSlot,
    input,OriginalFrameData.input,GaussianPrefixInput.input]
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | bank r=>cases r with
     | raw=>exact (hk .raw rfl).elim
     | rho=>exact (hk .real rfl).elim
     | delta=>exact (hk .imag rfl).elim
     | reader=>exact (hk .reader rfl).elim
     | _=>simp [state,prefixed,rawSlot]
   | _=>simp [state,rawSlot]

private theorem transfer_call (T : Store) (word : Bits) (hs:T .reader=word) (hd:T .vector=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (.transfer 0),default,state T⟩
  ⟨some (.copy default),default,state (transferred T)⟩ (20*(1+word.length)^2) := by
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] (getIO default)
 have hvar : (default : Symbol) = none := rfl
 simp only [List.length_nil,Nat.add_zero] at hc
 refine lift N S U transferCode transferCode_inj Label.transfer (.copy default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  default _ _ _ _ 0 default _ ⟨word.length+1,by simpa only [List.append_nil,hvar] using hr,hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [transferCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,hs,hd]
 · intro k;fin_cases k <;> simp [transferCode,state,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,transferred,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠.reader:=by intro hr;apply hk 0;subst r;rfl
     have hv:r≠.vector:=by intro hr;apply hk 1;subst r;rfl
     simp [state,transferred,hr,hv]
   | _=>rfl

private theorem copy_call (T : Store) (word : Bits) (hs:T .vector=word.reverse) (hd:T .normInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (.copy default),default,state T⟩
  ⟨some (.norm default),default,state (copied T)⟩ (PaidWordCopy.budget word) := by
 refine lift N S U copyCode copyCode_inj Label.copy (.norm default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.state,hs,hd]
 · intro k;cases k <;> simp [copyCode,state,PaidWordCopy.finalState,PaidWordCopy.state,copied,hs]
 · intro k hk;cases k with
   | bank r=>
     have hr:r≠.normInput:=by intro hr;apply hk .output;subst r;rfl
     simp [state,copied,hr]
   | _=>rfl

private theorem raw_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM→Label qN qS qU) (ret : Label qN qS qU)
 (hcode:∀l,program N S U (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (bits out : Bits) (time space : ℕ) (hs:T src=bits.reverse) (hd:T dst=[])
 (h:Runs M bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (labels default),default,state T⟩
  ⟨some ret,default,state (rawResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget bits.length time) := by
 refine lift N S U (rawCode src dst) (rawCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M bits out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,hd]
 · intro k;cases k <;> simp [state,rawCode,rawResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank r=>
     have hi:r≠src:=by intro hr;apply hk .raw;subst r;rfl
     have ho:r≠dst:=by intro hr;apply hk .output;subst r;rfl
     simp [state,rawResult,hi,ho]
   | _=>rfl

private theorem pack_call (T : Store) (rho delta : Frac) (x : Vec)
 (hp:T .rho=(RedundantGridTable.encode rho).reverse)
 (hr:T .radius=(RedundantGridTable.encode (OriginalFrameData.radiusFrac x)).reverse)
 (hd:T .delta=(RedundantGridTable.encode delta).reverse) (he:T .fuelInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (.pack default),default,state T⟩
  ⟨some (.fuel default),default,state (packed T (OriginalFrameData.fuelInput rho delta x))⟩
  (PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
   (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) (RedundantGridTable.encode delta) []) := by
 have hfuel : OriginalFrameData.fuelInput rho delta x =
   PaidIndexedScoreInputPack.outputWord (RedundantGridTable.encode rho)
     (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) (RedundantGridTable.encode delta) [] := by
   simpa only [PaidIndexedScoreInputPack.outputWord,List.nil_append] using
     OriginalFrameData.fuelInput_eq rho delta x
 refine lift N S U packCode packCode_inj Label.pack (.fuel default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec (RedundantGridTable.encode rho)
   (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) (RedundantGridTable.encode delta) []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hp,hr,hd,he]
 · intro k
   rw [hfuel]
   cases k <;> rfl
 · intro k hk;cases k with
   | bank r=>
     have hp:r≠.rho:=by intro hr;apply hk .target;subst r;rfl
     have hr:r≠.radius:=by intro hr;apply hk .precision;subst r;rfl
     have hd:r≠.delta:=by intro hr;apply hk .coordinates;subst r;rfl
     have he:r≠.fuelInput:=by intro hr;apply hk .output;subst r;rfl
     simp [state,packed,hp,hr,hd,he]
   | _=>rfl

private theorem handoff_call (T : Store) (count vector : Bits)
 (hc:T .count=count.reverse) (hv:T .vector=vector.reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some (.handoff default),default,state T⟩
  ⟨some .done,default,state (handed T (count++vector))⟩
  (PaidFractionMultiplicationAdditionHandoff.handoffBudget count.reverse vector.reverse) := by
 refine lift N S U handoffCode handoffCode_inj Label.handoff .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec count.reverse vector.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hc,hv,ho]
 · intro k;cases k <;> simp [state,handoffCode,handed,PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank r=>
     have hc:r≠.count:=by intro hr;apply hk .first;subst r;rfl
     have hv:r≠.vector:=by intro hr;apply hk .second;subst r;rfl
     have ho:r≠.output:=by intro hr;apply hk .input;subst r;rfl
     simp [state,handed,hc,hv,ho]
   | _=>rfl

/-- Child runs are auxiliary contracts of three fixed machines. Every child
input is produced physically from the sole original twenty natural fields. -/
theorem source_exec (rho delta : Frac) (x : Vec) (tN sN tS sS tU sU : ℕ)
 (hNR:Runs N (VectorNormRadiusData.encode x) (VectorNormRadiusData.output x) tN sN)
 (hSecond:Runs S (VectorNormRadiusData.output x) (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) tS sS)
 (hFuel:Runs U (OriginalFrameData.fuelInput rho delta x) (natBits (OriginalFrameData.count rho delta x)) tU sU) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) (initial rho delta x) ⟨none,default,finalState rho delta x⟩ (budget rho delta x tN tS tU) := by
 let T0:=prefixed rho delta x
 let T1:=transferred T0
 let T2:=copied T1
 let T3:=rawResult T2 .normInput .pair (VectorNormRadiusData.output x)
 let T4:=rawResult T3 .pair .radius (RedundantGridTable.encode (OriginalFrameData.radiusFrac x))
 let T5:=packed T4 (OriginalFrameData.fuelInput rho delta x)
 let T6:=rawResult T5 .fuelInput .count (natBits (OriginalFrameData.count rho delta x))
 let T7:=handed T6 (OriginalFrameData.frameInput rho delta x)
 have e0:=prefix_call N S U rho delta x
 have e1:=transfer_call N S U T0 (VectorNormRadiusData.encode x) rfl rfl
 have e2:=copy_call N S U T1 (VectorNormRadiusData.encode x) rfl rfl
 have e3:=raw_call N S U N .normInput .pair (by decide) Label.norm (.second default) (fun _=>rfl)
  T2 (VectorNormRadiusData.encode x) (VectorNormRadiusData.output x) tN sN rfl rfl hNR
 have e4:=raw_call N S U S .pair .radius (by decide) Label.second (.pack default) (fun _=>rfl)
  T3 (VectorNormRadiusData.output x) (RedundantGridTable.encode (OriginalFrameData.radiusFrac x)) tS sS rfl rfl hSecond
 have e5:=pack_call N S U T4 rho delta x rfl rfl rfl rfl
 have e6:=raw_call N S U U .fuelInput .count (by decide) Label.fuel (.handoff default) (fun _=>rfl)
  T5 (OriginalFrameData.fuelInput rho delta x) (natBits (OriginalFrameData.count rho delta x)) tU sU rfl rfl hFuel
 have e7:=handoff_call N S U T6 (natBits (OriginalFrameData.count rho delta x)) (VectorNormRadiusData.encode x) rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program N S U) ⟨some .done,default,state T7⟩ ⟨none,default,state T7⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans ed
 have hf:state T7=finalState rho delta x:=by
  funext k
  cases k with
  | bank r=>cases r <;> rfl
  | _=>rfl
 rw [hf] at ee
 exact ee

theorem initial_state {qN qS qU : ℕ} (rho delta : Frac) (x : Vec) :
 (initial rho delta x : Config qN qS qU).stk=Function.update (fun _=>[]) rawSlot (input rho delta x).reverse := rfl

theorem output (rho delta : Frac) (x : Vec) : finalState rho delta x outputSlot=(OriginalFrameData.frameInput rho delta x).reverse := by
 simp [finalState]

theorem outside (rho delta : Frac) (x : Vec) (k : Slot) (h:k≠outputSlot) : finalState rho delta x k=[] := by
 simp [finalState,h]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidOriginalFrame

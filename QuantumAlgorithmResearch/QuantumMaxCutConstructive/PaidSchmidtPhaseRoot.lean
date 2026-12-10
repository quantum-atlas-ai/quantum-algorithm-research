import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtPhaseResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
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

/-! The original eight fractions physically supply both phase and root.
The tolerance is copied before the complete phase machine consumes the
reconstructed original input. Both child calls and all packing are paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseRoot
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := SchmidtSpinorData.Vec
inductive Bank where
 | raw | reader | rho | delta | tail | deltaCopy | phaseInput | phase | root | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | prefix (k : PaidGaussianInput.Slot) | copy (k : PaidWordCopy.Slot)
 | pack (k : PaidIndexedScoreInputPack.Slot) | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (qP qR : ℕ) where
 | prefix (l : PaidGaussianInput.Label) | transfer (l : Fin 1) | copy (l : PaidWordCopy.Label)
 | pack (l : PaidIndexedScoreInputPack.Label) | phase (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qP)
 | root (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qR) | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (qP qR : ℕ) : Inhabited (Label qP qR) := ⟨.prefix default⟩
abbrev Local := PaidGaussianInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qP qR : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qP qR) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SchmidtPhaseData.originalInput
def tailWord (x y : Vec) := VectorNormRadiusData.encode x++VectorNormRadiusData.encode y
def output (rho delta : Frac) (x y : Vec) :=
 SchmidtPhaseData.originalOutput rho delta x y++SchmidtRootUpperData.output delta
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getPrefix (v : Local) := v.1
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank .rho | .imag=>.bank .delta | k=>.prefix k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .tail
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.bank .delta | .output=>.bank .deltaCopy | k=>.copy k
def packCode : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>.bank .rho | .precision=>.bank .delta | .coordinates=>.bank .tail
 | .output=>.bank .phaseInput | k=>.pack k
def rawCode (src dst : Bank) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank src | .output=>.bank dst | k=>.unary k
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank .phase | .second=>.bank .root | .input=>.bank .output | k=>.handoff k

def program {qP qR : ℕ}
 (P : TM0.Machine Symbol (Fin (qP+1))) (R : TM0.Machine Symbol (Fin (qR+1))) :
 Label qP qR→TM2.Stmt (fun _ : Slot=>Bool) (Label qP qR) Local
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.copy default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.pack default) getIO putIO (PaidWordCopy.program l)
 | .pack l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack (.phase default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .phase l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .phaseInput .phase) Label.phase (.root default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P l)
 | .root l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode .deltaCopy .root) Label.root (.handoff default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program R l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def prefixResult (rho delta : Frac) (tail : Bits) : Store
 | .reader=>tail | .rho=>(RedundantGridTable.encode rho).reverse
 | .delta=>(RedundantGridTable.encode delta).reverse | _=>[]
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .tail (T .reader).reverse
def copied (T : Store) : Store := Function.update T .deltaCopy (T .delta)
def packed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update (Function.update T .rho []) .delta []) .tail []) .phaseInput word.reverse
def rawResult (T : Store) (src dst : Bank) (word : Bits) : Store := Function.update (Function.update T src []) dst word.reverse
def handed (T : Store) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T .phase []) .root []) .output word.reverse
def initial {qP qR : ℕ} (rho delta : Frac) (x y : Vec) : Config qP qR := TM2.init rawSlot (input rho delta x y).reverse
def finalState (rho delta : Frac) (x y : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output rho delta x y).reverse
def budget (rho delta : Frac) (x y : Vec) (tP tR : ℕ) :=
 GaussianPrefixInput.budget (rho,delta) (tailWord x y)+20*(1+(tailWord x y).length)^2+
 PaidWordCopy.budget (RedundantGridTable.encode delta)+
 PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho) (RedundantGridTable.encode delta) (tailWord x y) []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (input rho delta x y).length tP+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode delta).length tR+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (SchmidtPhaseData.originalOutput rho delta x y).reverse (SchmidtRootUpperData.output delta).reverse+1

theorem input_eq (rho delta : Frac) (x y : Vec) : input rho delta x y =
 GaussianCodec.encode (rho,delta)++tailWord x y := SchmidtSpinorData.input_eq rho delta x y

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qP qR : ℕ}
variable (P : TM0.Machine Symbol (Fin (qP+1))) (R : TM0.Machine Symbol (Fin (qR+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qP qR) (ret : Label qP qR)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program P R (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program P R) hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem prefixCode_inj : Function.Injective prefixCode := by intro a b h;cases a <;> cases b <;> simp_all [prefixCode]
private theorem transferCode_inj : Function.Injective transferCode := by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem copyCode_inj : Function.Injective copyCode := by decide
private theorem packCode_inj : Function.Injective packCode := by decide
private theorem rawCode_inj (src dst : Bank) (h:src≠dst) : Function.Injective (rawCode src dst) := by intro a b he;cases a <;> cases b <;> simp_all [rawCode]
private theorem handoffCode_inj : Function.Injective handoffCode := by decide

private theorem prefix_call (rho delta : Frac) (x y : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) (initial rho delta x y)
 ⟨some (.transfer 0),default,state (prefixResult rho delta (tailWord x y))⟩
 (GaussianPrefixInput.budget (rho,delta) (tailWord x y)) := by
 have hi:initial (qP:=qP) (qR:=qR) rho delta x y=
  ⟨some (.prefix default),default,state (Function.update (fun _=>[]) .raw (input rho delta x y).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift P R prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec (rho,delta) (tailWord x y)) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,prefixCode,GaussianPrefixInput.input,input_eq]
 · intro k;cases k <;> simp [state,prefixCode,prefixResult,GaussianPrefixInput.finalState,PaidGaussianInput.state]
 · intro k hk;cases k with
   | bank b=>cases b <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .tail=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (.transfer 0),default,state T⟩
 ⟨some (.copy default),default,state (transferred T)⟩ (20*(1+word.length)^2) := by
 have hrun:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hclock:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hrun hclock
 refine lift P R transferCode transferCode_inj Label.transfer (.copy default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨word.length+1,hrun,hclock.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.reader:=by intro h;apply hk 0;subst b;rfl
     have he:b≠.tail:=by intro h;apply hk 1;subst b;rfl
     simp [state,transferred,hr,he]
   | _=>rfl

private theorem copy_call (T : Store) (word : Bits) (hs:T .delta=word.reverse) (ho:T .deltaCopy=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (.copy default),default,state T⟩
 ⟨some (.pack default),default,state (copied T)⟩ (PaidWordCopy.budget word) := by
 refine lift P R copyCode copyCode_inj Label.copy (.pack default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  _ _ _ _ default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,copyCode,PaidWordCopy.state,hs,ho]
 · intro k;cases k <;> simp [state,copyCode,copied,PaidWordCopy.finalState,PaidWordCopy.state,hs]
 · intro k hk;cases k with
   | bank b=>
     have ho:b≠.deltaCopy:=by intro he;apply hk .output;subst b;rfl
     simp [state,copied,ho]
   | _=>rfl

private theorem pack_call (T : Store) (rho delta tail word : Bits)
 (hr:T .rho=rho.reverse) (hd:T .delta=delta.reverse) (hv:T .tail=tail.reverse) (he:T .phaseInput=[])
 (hw:word=rho++(delta++tail)) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (.pack default),default,state T⟩
 ⟨some (.phase default),default,state (packed T word)⟩ (PaidIndexedScoreInputPack.budget rho delta tail []) := by
 rw [hw]
 refine lift P R packCode packCode_inj Label.pack (.phase default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  _ _ _ _ default _ (PaidIndexedScoreInputPack.source_exec rho delta tail []) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,packCode,PaidIndexedScoreInputPack.state,hr,hd,hv,he]
 · intro k;cases k <;> simp [state,packCode,packed,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord]
 · intro k hk;cases k with
   | bank b=>
     have hr:b≠.rho:=by intro h;apply hk .target;subst b;rfl
     have hd:b≠.delta:=by intro h;apply hk .precision;subst b;rfl
     have hv:b≠.tail:=by intro h;apply hk .coordinates;subst b;rfl
     have he:b≠.phaseInput:=by intro h;apply hk .output;subst b;rfl
     simp [state,packed,hr,hd,hv,he]
   | _=>rfl

private theorem raw_call {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
 (src dst : Bank) (hne:src≠dst) (labels : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q→Label qP qR) (ret : Label qP qR)
 (hcode:∀l,program P R (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (rawCode src dst) labels ret getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l))
 (T : Store) (word out : Bits) (time space : ℕ) (hs:T src=word.reverse) (ho:T dst=[])
 (h:Runs M word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (rawResult T src dst out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift P R (rawCode src dst) (rawCode_inj src dst hne) labels ret getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) hcode
  _ _ _ _ default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,ho]
 · intro k;cases k <;> simp [state,rawCode,rawResult,hne,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank b=>
     have hs:b≠src:=by intro he;apply hk .raw;subst b;rfl
     have ho:b≠dst:=by intro he;apply hk .output;subst b;rfl
     simp [state,rawResult,hs,ho]
   | _=>rfl

private theorem handoff_call (T : Store) (left right : Bits)
 (hl:T .phase=left.reverse) (hr:T .root=right.reverse) (ho:T .output=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some (.handoff default),default,state T⟩
 ⟨some .done,default,state (handed T (left++right))⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse) := by
 refine lift P R handoffCode handoffCode_inj Label.handoff .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases k <;> simp [state,handoffCode,handed,PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank b=>
     have hl:b≠.phase:=by intro he;apply hk .first;subst b;rfl
     have hr:b≠.root:=by intro he;apply hk .second;subst b;rfl
     have ho:b≠.output:=by intro he;apply hk .input;subst b;rfl
     simp [state,handed,hl,hr,ho]
   | _=>rfl

private theorem terminal_ledger (rho delta : Frac) (tail original phase root out : Bits) :
 let T0:=prefixResult rho delta tail
 let T1:=transferred T0
 let T2:=copied T1
 let T3:=packed T2 original
 let T4:=rawResult T3 .phaseInput .phase phase
 let T5:=rawResult T4 .deltaCopy .root root
 let T6:=handed T5 out
 state T6=Function.update (fun _=>[]) outputSlot out.reverse := by
 dsimp only
 funext k
 cases k with
 | bank b=>cases b <;> rfl
 | _=>rfl

/-- Both child runs are executed on the physically copied and packed input.
The statement retains their actual time/space bounds and pays both wrappers. -/
theorem source_exec (rho delta : Frac) (x y : Vec) (tP sP tR sR : ℕ)
 (hP:Runs P (input rho delta x y) (SchmidtPhaseData.originalOutput rho delta x y) tP sP)
 (hR:Runs R (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta) tR sR) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) (initial rho delta x y) ⟨none,default,finalState rho delta x y⟩ (budget rho delta x y tP tR) := by
 let T0:=prefixResult rho delta (tailWord x y)
 let T1:=transferred T0
 let T2:=copied T1
 let T3:=packed T2 (input rho delta x y)
 let T4:=rawResult T3 .phaseInput .phase (SchmidtPhaseData.originalOutput rho delta x y)
 let T5:=rawResult T4 .deltaCopy .root (SchmidtRootUpperData.output delta)
 let T6:=handed T5 (output rho delta x y)
 have e0:=prefix_call P R rho delta x y
 have e1:=transfer_call P R T0 (tailWord x y) rfl rfl
 have e2:=copy_call P R T1 (RedundantGridTable.encode delta) rfl rfl
 have hw:input rho delta x y=RedundantGridTable.encode rho++(RedundantGridTable.encode delta++tailWord x y):=by
  rw [input_eq];simp only [GaussianCodec.encode,List.append_assoc]
 have e3:=pack_call P R T2 (RedundantGridTable.encode rho) (RedundantGridTable.encode delta)
  (tailWord x y) (input rho delta x y) rfl rfl rfl rfl hw
 have e4:=raw_call P R P .phaseInput .phase (by decide) Label.phase (.root default) (fun _=>rfl)
  T3 (input rho delta x y) (SchmidtPhaseData.originalOutput rho delta x y) tP sP rfl rfl hP
 have e5:=raw_call P R R .deltaCopy .root (by decide) Label.root (.handoff default) (fun _=>rfl)
  T4 (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta) tR sR rfl rfl hR
 have e6:=handoff_call P R T5 (SchmidtPhaseData.originalOutput rho delta x y)
  (SchmidtRootUpperData.output delta) rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P R) ⟨some .done,default,state T6⟩ ⟨none,default,state T6⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans ed
 have hf:state T6=finalState rho delta x y:=terminal_ledger rho delta (tailWord x y) (input rho delta x y)
  (SchmidtPhaseData.originalOutput rho delta x y) (SchmidtRootUpperData.output delta) (output rho delta x y)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 omega

theorem output_only (rho delta : Frac) (x y : Vec) : finalState rho delta x y outputSlot=(output rho delta x y).reverse:=by simp [finalState]
theorem outside (rho delta : Frac) (x y : Vec) (k : Slot) (h:k≠outputSlot) : finalState rho delta x y k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtPhaseRoot

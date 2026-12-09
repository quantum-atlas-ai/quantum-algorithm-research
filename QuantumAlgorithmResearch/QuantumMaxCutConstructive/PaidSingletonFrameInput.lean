import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonFrameData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The original accuracy and radius are retained while the actual singleton
bit and vector are consumed by a signed-vector child. Real handoffs join the
retained fraction fields and the resulting signed vector for the frame. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonFrameData

inductive Bank where
 | raw | reader | accuracy | rho | signInput | signed | fields | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | prefix (k : PaidGaussianInput.Slot)
 | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | prefix (l : PaidGaussianInput.Label) | transfer (l : Fin 1)
 | sign (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q) | fields (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | finish (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.prefix default⟩
abbrev Local := PaidGaussianInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := SingletonFrameData.input
abbrev output := SingletonFrameData.prepared
def signInput (b : Bool) (x : Vec) := SingletonSignedVectorData.input b x
def signOutput (b : Bool) (x : Vec) := SingletonSignedVectorData.output b x
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getPrefix (v : Local) := v.1
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank .accuracy | .imag=>.bank .rho | k=>.prefix k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .signInput
def rawCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank .signInput | .output=>.bank .signed | k=>.unary k
def handFirst (b : Bool) : Bank := if b then .fields else .accuracy
def handSecond (b : Bool) : Bank := if b then .signed else .rho
def handOutput (b : Bool) : Bank := if b then .output else .fields
def handoffCode (b : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (handFirst b) | .second=>.bank (handSecond b) | .input=>.bank (handOutput b) | k=>.handoff k

def program {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1))) :
 Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.sign default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .sign l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt rawCode Label.sign (.fields default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D l)
 | .fields l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode false) Label.fields (.finish default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .finish l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode true) Label.finish .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def prefixResult (z rho : Frac) (tail : Bits) : Store
 | .reader=>tail | .accuracy=>(RedundantGridTable.encode z).reverse
 | .rho=>(RedundantGridTable.encode rho).reverse | _=>[]
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .signInput (T .reader).reverse
def produced (T : Store) (word : Bits) : Store := Function.update (Function.update T .signInput []) .signed word.reverse
def handed (T : Store) (b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (handFirst b) []) (handSecond b) []) (handOutput b) word.reverse
def initial {q : ℕ} (z rho : Frac) (b : Bool) (x : Vec) : Config q := TM2.init rawSlot (input z rho b x).reverse
def finalState (z rho : Frac) (b : Bool) (x : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output z rho b x).reverse

/-- General input and output for the same actual program: only the tail is
transformed by the fixed child; both original fractions are retained. -/
def inputTail (z rho : Frac) (tail : Bits) := GaussianCodec.encode (z,rho)++tail
def outputTail (z rho : Frac) (out : Bits) := GaussianCodec.encode (z,rho)++out
def initialTail {q : ℕ} (z rho : Frac) (tail : Bits) : Config q :=
 TM2.init rawSlot (inputTail z rho tail).reverse
def finalTail (z rho : Frac) (out : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (outputTail z rho out).reverse
def budgetTail (z rho : Frac) (tail out : Bits) (time : ℕ) :=
 GaussianPrefixInput.budget (z,rho) tail+20*(1+tail.length)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget tail.length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode z).reverse (RedundantGridTable.encode rho).reverse+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (GaussianCodec.encode (z,rho)).reverse out.reverse+1

def budget (z rho : Frac) (b : Bool) (x : Vec) (time : ℕ) :=
 GaussianPrefixInput.budget (z,rho) (signInput b x)+20*(1+(signInput b x).length)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (signInput b x).length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode z).reverse (RedundantGridTable.encode rho).reverse+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (GaussianCodec.encode (z,rho)).reverse (signOutput b x).reverse+1

theorem input_eq (z rho : Frac) (b : Bool) (x : Vec) : input z rho b x=GaussianCodec.encode (z,rho)++signInput b x := rfl
theorem output_eq (z rho : Frac) (b : Bool) (x : Vec) : output z rho b x=GaussianCodec.encode (z,rho)++signOutput b x := rfl

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {q : ℕ}
variable (D : TM0.Machine Symbol (Fin (q+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label q) (ret : Label q)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M (program D) hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem prefixCode_inj : Function.Injective prefixCode := by intro a b h;cases a <;> cases b <;> simp_all [prefixCode]
private theorem transferCode_inj : Function.Injective transferCode := by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [transferCode]
private theorem rawCode_inj : Function.Injective rawCode := by decide
private theorem handoffCode_inj (b : Bool) : Function.Injective (handoffCode b) := by cases b <;> decide

private theorem prefix_call (z rho : Frac) (b : Bool) (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho b x)
 ⟨some (.transfer 0),default,state (prefixResult z rho (signInput b x))⟩
 (GaussianPrefixInput.budget (z,rho) (signInput b x)) := by
 have hi:initial (q:=q) z rho b x=
  ⟨some (.prefix default),default,state (Function.update (fun _=>[]) .raw (input z rho b x).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift D prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec (z,rho) (signInput b x)) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,prefixCode,GaussianPrefixInput.input,input_eq]
 · intro k;cases k <;> simp [state,prefixCode,prefixResult,GaussianPrefixInput.finalState,PaidGaussianInput.state]
 · intro k hk;cases k with
   | bank k=>cases k <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem prefix_tail_call (z rho : Frac) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail)
 ⟨some (.transfer 0),default,state (prefixResult z rho tail)⟩
 (GaussianPrefixInput.budget (z,rho) tail) := by
 have hi:initialTail (q:=q) z rho tail=
  ⟨some (.prefix default),default,state (Function.update (fun _=>[]) .raw (inputTail z rho tail).reverse)⟩:=by
  unfold initialTail TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift D prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec (z,rho) tail) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,prefixCode,GaussianPrefixInput.input,inputTail]
 · intro k;cases k <;> simp [state,prefixCode,prefixResult,GaussianPrefixInput.finalState,PaidGaussianInput.state]
 · intro k hk;cases k with
   | bank k=>cases k <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .signInput=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (.transfer 0),default,state T⟩
 ⟨some (.sign default),default,state (transferred T)⟩ (20*(1+word.length)^2) := by
 have hrun:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hclock:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hrun hclock
 refine lift D transferCode transferCode_inj Label.transfer (.sign default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _=>rfl)
  _ _ _ _ 0 _ ⟨word.length+1,hrun,hclock.le.trans (by nlinarith)⟩ ?_ ?_ ?_
 · intro k;fin_cases k <;> simp [state,transferCode,hr,he]
 · intro k;fin_cases k <;> simp [state,transferCode,transferred,hr]
 · intro k hk;cases k with
   | bank k=>
     have hr:k≠.reader:=by intro h;apply hk 0;subst k;rfl
     have he:k≠.signInput:=by intro h;apply hk 1;subst k;rfl
     simp [state,transferred,hr,he]
   | _=>rfl

private theorem raw_call (T : Store) (word out : Bits) (time space : ℕ)
 (hs:T .signInput=word.reverse) (ho:T .signed=[]) (h:Runs D word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (.sign default),default,state T⟩
 ⟨some (.fields default),default,state (produced T out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift D rawCode rawCode_inj Label.sign (.fields default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D) (fun _=>rfl)
  _ _ _ _ default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec D word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,ho]
 · intro k;cases k <;> simp [state,rawCode,produced,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank k=>
     have hs:k≠.signInput:=by intro h;apply hk .raw;subst k;rfl
     have ho:k≠.signed:=by intro h;apply hk .output;subst k;rfl
     simp [state,produced,hs,ho]
   | _=>rfl

private theorem handoff_call (b : Bool) (labels : PaidFractionMultiplicationAdditionHandoff.Label→Label q)
 (ret : Label q)
 (hcode:∀l,program D (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode b) labels ret getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l))
 (T : Store) (left right : Bits) (hl:T (handFirst b)=left.reverse) (hr:T (handSecond b)=right.reverse) (ho:T (handOutput b)=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (labels default),default,state T⟩
 ⟨some ret,default,state (handed T b (left++right))⟩
 (PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse) := by
 refine lift D (handoffCode b) (handoffCode_inj b) labels ret getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program hcode
  _ _ _ _ default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,handoffCode,PaidFractionMultiplicationAdditionHandoff.state,hl,hr,ho]
 · intro k;cases b <;> cases k <;> simp [state,handoffCode,handed,handFirst,handSecond,handOutput,
    PaidFractionMultiplicationAdditionHandoff.state,List.reverse_append]
 · intro k hk;cases k with
   | bank k=>
     have hl:k≠handFirst b:=by intro h;apply hk .first;subst k;rfl
     have hr:k≠handSecond b:=by intro h;apply hk .second;subst k;rfl
     have ho:k≠handOutput b:=by intro h;apply hk .input;subst k;rfl
     simp [state,handed,hl,hr,ho]
   | _=>rfl

private theorem terminal_ledger (z rho : Frac) (tail signed fields out : Bits) :
 let T0:=prefixResult z rho tail
 let T1:=transferred T0
 let T2:=produced T1 signed
 let T3:=handed T2 false fields
 let T4:=handed T3 true out
 state T4=Function.update (fun _=>[]) outputSlot out.reverse := by
 dsimp only
 funext k
 cases k with
 | bank k=>cases k <;> rfl
 | _=>rfl

/-- The actual singleton sign bit and vector enter the child machine. Its
time and space, and both physical input handoffs, are retained in the run. -/
theorem source_exec (z rho : Frac) (b : Bool) (x : Vec) (time space : ℕ)
 (hD:Runs D (signInput b x) (signOutput b x) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho b x) ⟨none,default,finalState z rho b x⟩ (budget z rho b x time) := by
 let T0:=prefixResult z rho (signInput b x)
 let T1:=transferred T0
 let T2:=produced T1 (signOutput b x)
 let T3:=handed T2 false (GaussianCodec.encode (z,rho))
 let T4:=handed T3 true (output z rho b x)
 have e0:=prefix_call D z rho b x
 have e1:=transfer_call D T0 (signInput b x) rfl rfl
 have e2:=raw_call D T1 (signInput b x) (signOutput b x) time space rfl rfl hD
 have e3:=handoff_call D false Label.fields (.finish default) (fun _=>rfl)
  T2 (RedundantGridTable.encode z) (RedundantGridTable.encode rho) rfl rfl rfl
 have hg:RedundantGridTable.encode z++RedundantGridTable.encode rho=GaussianCodec.encode (z,rho):=rfl
 rw [hg] at e3
 have e4:=handoff_call D true Label.finish .done (fun _=>rfl)
  T3 (GaussianCodec.encode (z,rho)) (signOutput b x) rfl rfl rfl
 rw [←output_eq z rho b x] at e4
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some .done,default,state T4⟩ ⟨none,default,state T4⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans ed)
 have hf:state T4=finalState z rho b x:=terminal_ledger z rho (signInput b x) (signOutput b x) (GaussianCodec.encode (z,rho)) (output z rho b x)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 omega

/-- The identical paid program works for any child on the actual original
tail. The input fractions are physically retained and reassembled. -/
theorem source_exec_tail (z rho : Frac) (tail out : Bits) (time space : ℕ)
 (hD:Runs D tail out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail) ⟨none,default,finalTail z rho out⟩
  (budgetTail z rho tail out time) := by
 let T0:=prefixResult z rho tail
 let T1:=transferred T0
 let T2:=produced T1 out
 let T3:=handed T2 false (GaussianCodec.encode (z,rho))
 let T4:=handed T3 true (outputTail z rho out)
 have e0:=prefix_tail_call D z rho tail
 have e1:=transfer_call D T0 tail rfl rfl
 have e2:=raw_call D T1 tail out time space rfl rfl hD
 have e3:=handoff_call D false Label.fields (.finish default) (fun _=>rfl)
  T2 (RedundantGridTable.encode z) (RedundantGridTable.encode rho) rfl rfl rfl
 have hg:RedundantGridTable.encode z++RedundantGridTable.encode rho=GaussianCodec.encode (z,rho):=rfl
 rw [hg] at e3
 have e4:=handoff_call D true Label.finish .done (fun _=>rfl)
  T3 (GaussianCodec.encode (z,rho)) out rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some .done,default,state T4⟩ ⟨none,default,state T4⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans ed)
 have hf:state T4=finalTail z rho out:=terminal_ledger z rho tail out (GaussianCodec.encode (z,rho)) (outputTail z rho out)
 rw [hf] at ee
 exact ee

theorem outputTail_only (z rho : Frac) (out : Bits) :
 finalTail z rho out outputSlot=(outputTail z rho out).reverse:=by simp [finalTail,outputSlot]

theorem outsideTail (z rho : Frac) (out : Bits) (k : Slot) (h:k≠outputSlot) :
 finalTail z rho out k=[]:=by simp [finalTail,h]

theorem output_only (z rho : Frac) (b : Bool) (x : Vec) : finalState z rho b x outputSlot=(output z rho b x).reverse:=by simp [finalState,outputSlot]
theorem outside (z rho : Frac) (b : Bool) (x : Vec) (k : Slot) (h:k≠outputSlot) : finalState z rho b x k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonFrameInput

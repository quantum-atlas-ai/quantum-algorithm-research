import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSchmidtData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPrefixInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.UniformBqp.FiniteGateWord.QmaCompleteness
import Qatlib.Papers.MonteCarloInt20.MainResults.ControlledGrover
open Qatlib.Papers.MonteCarloInt20.MainResults.ControlledGrover
open Qatlib.Concepts.UniformBqp.FiniteGateWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! An original accuracy, radius and two vectors physically produce the input
for the reciprocal Schmidt word machine. The denominator child consumes the
actual accuracy bank; all retained data and both handoffs are real stack work. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData

inductive Bank where
 | raw | reader | accuracy | rho | tail | body | number | output
 deriving DecidableEq,Fintype
inductive Slot where
 | bank (b : Bank) | prefix (k : PaidGaussianInput.Slot)
 | unary (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label (q : ℕ) where
 | prefix (l : PaidGaussianInput.Label) | transfer (l : Fin 1)
 | body (l : PaidFractionMultiplicationAdditionHandoff.Label) | number (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q)
 | finish (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.prefix default⟩
abbrev Local := PaidGaussianInput.Local × Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q) Local
abbrev Store := Bank→Bits
abbrev rawSlot : Slot := .bank .raw
abbrev outputSlot : Slot := .bank .output
abbrev input := DyadicSchmidtData.input
abbrev output := DyadicSchmidtData.prepared
def tailWord (x y : Vec) := VectorNormRadiusData.encode x++VectorNormRadiusData.encode y
def state (T : Store) : Slot→Bits | .bank b=>T b | _=>[]
def getPrefix (v : Local) := v.1
def putPrefix (v : Local) (w : PaidGaussianInput.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1,w,v.2.2)
def getRaw (v : Local) := v.2.2
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)
def prefixCode : PaidGaussianInput.Slot→Slot
 | .raw=>.bank .raw | .reader=>.bank .reader | .real=>.bank .accuracy | .imag=>.bank .rho | k=>.prefix k
def transferCode : Fin 2→Slot | 0=>.bank .reader | _=>.bank .tail
def rawCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>.bank .accuracy | .output=>.bank .number | k=>.unary k
def handFirst (b : Bool) : Bank := if b then .number else .rho
def handSecond (b : Bool) : Bank := if b then .body else .tail
def handOutput (b : Bool) : Bank := if b then .output else .body
def handoffCode (b : Bool) : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.bank (handFirst b) | .second=>.bank (handSecond b) | .input=>.bank (handOutput b) | k=>.handoff k

def program {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1))) :
 Label q→TM2.Stmt (fun _ : Slot=>Bool) (Label q) Local
 | .prefix l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prefixCode Label.prefix (.transfer 0) getPrefix putPrefix (PaidGaussianInput.program l)
 | .transfer l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.body default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
 | .body l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode false) Label.body (.number default) getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .number l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt rawCode Label.number (.finish default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D l)
 | .finish l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (handoffCode true) Label.finish .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def prefixResult (z rho : Frac) (tail : Bits) : Store
 | .reader=>tail | .accuracy=>(RedundantGridTable.encode z).reverse
 | .rho=>(RedundantGridTable.encode rho).reverse | _=>[]
def transferred (T : Store) : Store := Function.update (Function.update T .reader []) .tail (T .reader).reverse
def handed (T : Store) (b : Bool) (word : Bits) : Store :=
 Function.update (Function.update (Function.update T (handFirst b) []) (handSecond b) []) (handOutput b) word.reverse
def produced (T : Store) (word : Bits) : Store := Function.update (Function.update T .accuracy []) .number word.reverse
def initial {q : ℕ} (z rho : Frac) (x y : Vec) : Config q := TM2.init rawSlot (input z rho x y).reverse
def finalState (z rho : Frac) (x y : Vec) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (output z rho x y).reverse

/-- General ABI for the same program: the suffix is retained as actual bytes. -/
def inputTail (z rho : Frac) (tail : Bits) := GaussianCodec.encode (z,rho)++tail
def outputTail (z rho : Frac) (tail : Bits) :=
 natBits (N z)++(RedundantGridTable.encode rho++tail)
def initialTail {q : ℕ} (z rho : Frac) (tail : Bits) : Config q :=
 TM2.init rawSlot (inputTail z rho tail).reverse
def finalTail (z rho : Frac) (tail : Bits) : Slot→Bits :=
 Function.update (fun _=>[]) outputSlot (outputTail z rho tail).reverse
def budgetTail (z rho : Frac) (tail : Bits) (time : ℕ) :=
 GaussianPrefixInput.budget (z,rho) tail+20*(1+tail.length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode rho).reverse tail.reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode z).length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (N z)).reverse
  (RedundantGridTable.encode rho++tail).reverse+1

def budget (z rho : Frac) (x y : Vec) (time : ℕ) :=
 GaussianPrefixInput.budget (z,rho) (tailWord x y)+20*(1+(tailWord x y).length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode rho).reverse (tailWord x y).reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode z).length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (N z)).reverse (body rho x y).reverse+1

theorem input_eq (z rho : Frac) (x y : Vec) : input z rho x y=GaussianCodec.encode (z,rho)++tailWord x y := rfl
theorem body_eq (rho : Frac) (x y : Vec) : body rho x y=RedundantGridTable.encode rho++tailWord x y := rfl
theorem output_eq (z rho : Frac) (x y : Vec) : output z rho x y=natBits (N z)++body rho x y :=
 DyadicSchmidtData.prepared_eq z rho x y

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

private theorem prefix_call (z rho : Frac) (x y : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho x y)
 ⟨some (.transfer 0),default,state (prefixResult z rho (tailWord x y))⟩
 (GaussianPrefixInput.budget (z,rho) (tailWord x y)) := by
 have hi:initial (q:=q) z rho x y=
  ⟨some (.prefix default),default,state (Function.update (fun _=>[]) .raw (input z rho x y).reverse)⟩:=by
  unfold initial TM2.init;congr 1;funext k;cases k <;> simp [state,rawSlot,Function.update_apply]
 rw [hi]
 refine lift D prefixCode prefixCode_inj Label.prefix (.transfer 0) getPrefix putPrefix
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianInput.program (fun _=>rfl)
  _ _ _ _ default _ (GaussianPrefixInput.source_exec (z,rho) (tailWord x y)) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,prefixCode,GaussianPrefixInput.input,input_eq]
 · intro k;cases k <;> simp [state,prefixCode,prefixResult,GaussianPrefixInput.finalState,PaidGaussianInput.state]
 · intro k hk;cases k with
   | bank b=>cases b <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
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
   | bank b=>cases b <;> first | rfl | exact (hk .raw rfl).elim | exact (hk .reader rfl).elim | exact (hk .real rfl).elim | exact (hk .imag rfl).elim
   | _=>rfl

private theorem transfer_call (T : Store) (word : Bits) (hr:T .reader=word) (he:T .tail=[]) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (.transfer 0),default,state T⟩
 ⟨some (.body default),default,state (transferred T)⟩ (20*(1+word.length)^2) := by
 have hrun:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run word [] none
 have hclock:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock word [] none
 simp only [List.append_nil,List.length_nil,Nat.add_zero] at hrun hclock
 refine lift D transferCode transferCode_inj Label.transfer (.body default) getIO putIO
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
   | bank r=>
     have hl:r≠handFirst b:=by intro he;apply hk .first;subst r;rfl
     have hr:r≠handSecond b:=by intro he;apply hk .second;subst r;rfl
     have ho:r≠handOutput b:=by intro he;apply hk .input;subst r;rfl
     simp [state,handed,hl,hr,ho]
   | _=>rfl

private theorem raw_call (T : Store) (word out : Bits) (time space : ℕ)
 (hs:T .accuracy=word.reverse) (ho:T .number=[]) (h:Runs D word out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some (.number default),default,state T⟩
 ⟨some (.finish default),default,state (produced T out)⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift D rawCode rawCode_inj Label.number (.finish default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program D) (fun _=>rfl)
  _ _ _ _ default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec D word out time space h) ?_ ?_ ?_
 · intro k;cases k <;> simp [state,rawCode,hs,ho]
 · intro k;cases k <;> simp [state,rawCode,produced,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
 · intro k hk;cases k with
   | bank b=>
     have hs:b≠.accuracy:=by intro he;apply hk .raw;subst b;rfl
     have ho:b≠.number:=by intro he;apply hk .output;subst b;rfl
     simp [state,produced,hs,ho]
   | _=>rfl

private theorem terminal_ledger (z rho : Frac) (tail bodyWord number out : Bits) :
 let T0:=prefixResult z rho tail
 let T1:=transferred T0
 let T2:=handed T1 false bodyWord
 let T3:=produced T2 number
 let T4:=handed T3 true out
 state T4=Function.update (fun _=>[]) outputSlot out.reverse := by
 dsimp only
 funext k
 cases k with
 | bank b=>cases b <;> rfl
 | _=>rfl

/-- The child consumes the actual accuracy field; the two vector words and
radius are preserved only by the explicit transfers and handoffs above. -/
theorem source_exec (z rho : Frac) (x y : Vec) (time space : ℕ)
 (hD:Runs D (RedundantGridTable.encode z) (natBits (N z)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho x y) ⟨none,default,finalState z rho x y⟩ (budget z rho x y time) := by
 let T0:=prefixResult z rho (tailWord x y)
 let T1:=transferred T0
 let T2:=handed T1 false (body rho x y)
 let T3:=produced T2 (natBits (N z))
 let T4:=handed T3 true (output z rho x y)
 have e0:=prefix_call D z rho x y
 have e1:=transfer_call D T0 (tailWord x y) rfl rfl
 have e2:=handoff_call D false Label.body (.number default) (fun _=>rfl)
  T1 (RedundantGridTable.encode rho) (tailWord x y) rfl rfl rfl
 rw [←body_eq rho x y] at e2
 have e3:=raw_call D T2 (RedundantGridTable.encode z) (natBits (N z)) time space rfl rfl hD
 have e4:=handoff_call D true Label.finish .done (fun _=>rfl)
  T3 (natBits (N z)) (body rho x y) rfl rfl rfl
 rw [←output_eq z rho x y] at e4
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some .done,default,state T4⟩ ⟨none,default,state T4⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans ed)
 have hf:state T4=finalState z rho x y:=terminal_ledger z rho (tailWord x y) (body rho x y) (natBits (N z)) (output z rho x y)
 rw [hf] at ee
 apply ee.mono
 unfold budget
 omega

/-- The identical paid program accepts an arbitrary actual suffix: no vector
or host-provided intermediate is assumed, and every other final slot is empty. -/
theorem source_exec_tail (z rho : Frac) (tail : Bits) (time space : ℕ)
 (hD:Runs D (RedundantGridTable.encode z) (natBits (N z)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initialTail z rho tail) ⟨none,default,finalTail z rho tail⟩
  (budgetTail z rho tail time) := by
 let bodyWord:=RedundantGridTable.encode rho++tail
 let T0:=prefixResult z rho tail
 let T1:=transferred T0
 let T2:=handed T1 false bodyWord
 let T3:=produced T2 (natBits (N z))
 let T4:=handed T3 true (outputTail z rho tail)
 have e0:=prefix_tail_call D z rho tail
 have e1:=transfer_call D T0 tail rfl rfl
 have e2:=handoff_call D false Label.body (.number default) (fun _=>rfl)
  T1 (RedundantGridTable.encode rho) tail rfl rfl rfl
 have e3:=raw_call D T2 (RedundantGridTable.encode z) (natBits (N z)) time space rfl rfl hD
 have e4:=handoff_call D true Label.finish .done (fun _=>rfl)
  T3 (natBits (N z)) bodyWord rfl rfl rfl
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) ⟨some .done,default,state T4⟩ ⟨none,default,state T4⟩ 1:=⟨1,rfl,le_rfl⟩
 have ee:=(((((e0.trans e1).trans e2).trans e3).trans e4).trans ed)
 have hf:state T4=finalTail z rho tail:=terminal_ledger z rho tail bodyWord (natBits (N z)) (outputTail z rho tail)
 rw [hf] at ee
 dsimp only [bodyWord] at ee
 apply ee.mono
 unfold budgetTail
 omega

theorem outputTail_only (z rho : Frac) (tail : Bits) :
 finalTail z rho tail outputSlot=(outputTail z rho tail).reverse:=by simp [finalTail,outputSlot]
theorem outsideTail (z rho : Frac) (tail : Bits) (k : Slot) (h:k≠outputSlot) :
 finalTail z rho tail k=[]:=by simp [finalTail,h]

theorem output_only (z rho : Frac) (x y : Vec) : finalState z rho x y outputSlot=(output z rho x y).reverse:=by simp [finalState,outputSlot]
theorem outside (z rho : Frac) (x y : Vec) (k : Slot) (h:k≠outputSlot) : finalState z rho x y k=[]:=by simp [finalState,h]
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput

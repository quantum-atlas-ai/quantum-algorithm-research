import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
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

/-! Absolute value from the original four fraction fields. A real copy feeds
one fixed sign machine. Negation is paid on both paths; the actual singleton
sign selects which physical word is drained and which is packed for output.
No normalization or replacement of the original redundant fields occurs. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAbsolute
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Slot where
 | source | copy (k : PaidWordCopy.Slot) | sign (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 | flag | negative (k : PaidFractionNegation.Slot)
 | pack (b : Bool) (k : PaidIndexedScoreInputPack.Slot) | output
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | copy (l : PaidWordCopy.Label) | sign (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM)
 | negative (l : PaidFractionNegation.Label) | branch | drain (b : Bool) (l : Fin 1)
 | pack (b : Bool) (l : PaidIndexedScoreInputPack.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.copy default⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFractionNegation.Local × Symbol
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label qM) Local
abbrev rawSlot : Slot := .source
abbrev outputSlot : Slot := .output
abbrev absFrac := VectorNormRadiusData.absFrac

def getRaw (v : Local) := v.1
def putRaw (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (w,v.2)
def getNeg (v : Local) := v.2.1
def putNeg (v : Local) (w : PaidFractionNegation.Local) : Local := (v.1,w,v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,v.2.1,w)
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>.source | .output=>.sign .raw | k=>.copy k
def signCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .output=>.flag | k=>.sign k
def negCode : PaidFractionNegation.Slot→Slot | .source=>.source | k=>.negative k
def selectedSlot (b : Bool) : Slot := if b then .negative .output else .source
def loserSlot (b : Bool) : Slot := if b then .source else .negative .output
def packCode (b : Bool) : PaidIndexedScoreInputPack.Slot→Slot
 | .target=>selectedSlot b | .output=>.output | k=>.pack b k

def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM→TM2.Stmt (fun _ : Slot=>Bool) (Label qM) Local
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.sign default) getIO putIO (PaidWordCopy.program l)
 | .sign l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt signCode Label.sign (.negative default) getRaw putRaw (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .negative l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt negCode Label.negative .branch getNeg putNeg (PaidFractionNegation.program l)
 | .branch=>.pop .flag putIO (.branch (fun v=>(getIO v).getD false)
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain true 0)))
    (.load (fun v=>putIO v default) (.goto (fun _=>.drain false 0))))
 | .drain b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1=>loserSlot b) (Label.drain b) (.pack b default) getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
 | .pack b l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode b) (Label.pack b) .done getIO putIO (PaidIndexedScoreInputPack.program l)
 | .done=>.load (fun _=>default) .halt
structure Store where
 source : Bits
 signInput : Bits
 flag : Bits
 negative : Bits
 output : Bits

def state (X : Store) : Slot→Bits
 | .source=>X.source | .sign k=>if k=.raw then X.signInput else [] | .flag=>X.flag
 | .negative k=>if k=.output then X.negative else [] | .output=>X.output | _=>[]
def input (x : Frac) := RedundantGridTable.encode x
def initial {qM : ℕ} (x : Frac) : Config qM := TM2.init rawSlot (input x).reverse
def finalState (x : Frac) : Slot→Bits := Function.update (fun _=>[]) outputSlot (input (absFrac x)).reverse
def drainFee (word : Bits) := word.length^2+3*word.length+3
def budget (x : Frac) (time : ℕ) := PaidWordCopy.budget (input x)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (input x).length time+
 PaidFractionNegation.budget x+20+drainFee (input x)+drainFee (input (neg x))+
 PaidIndexedScoreInputPack.budget (input x) [] [] []+PaidIndexedScoreInputPack.budget (input (neg x)) [] [] []+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label qM) (ret : Label qM)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (N : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program M (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (N l))
 (v : Local) (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution N ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l),v,X⟩ ⟨some ret,put v last,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp N (program M) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem copyCode_inj : Function.Injective copyCode := by decide
private theorem signCode_inj : Function.Injective signCode := by decide
private theorem negCode_inj : Function.Injective negCode := by decide
private theorem packCode_inj (b : Bool) : Function.Injective (packCode b) := by cases b <;> decide

private theorem copy_call (word : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.copy default),default,state ⟨word.reverse,[],[],[],[]⟩⟩
 ⟨some (.sign default),default,state ⟨word.reverse,word.reverse,[],[],[]⟩⟩ (PaidWordCopy.budget word) := by
 refine lift M copyCode copyCode_inj Label.copy (.sign default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec word) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | sign j=>cases j <;> first | exact (hk .output rfl).elim | rfl
   | _=>rfl

private theorem sign_call (word : Bits) (b : Bool) (time space : ℕ) (h:Runs M word [b] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.sign default),default,state ⟨word.reverse,word.reverse,[],[],[]⟩⟩
 ⟨some (.negative default),default,state ⟨word.reverse,[],[b],[],[]⟩⟩ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time) := by
 refine lift M signCode signCode_inj Label.sign (.negative default) getRaw putRaw
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M word [b] time space h) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | sign j=>cases j <;> first | exact (hk .raw rfl).elim | rfl
   | flag=>exact (hk .output rfl).elim
   | _=>rfl

private theorem negative_call (x : Frac) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.negative default),default,state ⟨(input x).reverse,[],[b],[],[]⟩⟩
 ⟨some .branch,default,state ⟨(input x).reverse,[],[b],(input (neg x)).reverse,[]⟩⟩ (PaidFractionNegation.budget x) := by
 refine lift M negCode negCode_inj Label.negative .branch getNeg putNeg
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionNegation.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidFractionNegation.source_exec x) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro k hk;cases k with
   | source=>exact (hk .source rfl).elim
   | negative j=>cases j <;> first | exact (hk .output rfl).elim | rfl
   | _=>rfl

private theorem branch_call (source negative : Bits) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .branch,default,state ⟨source,[],[b],negative,[]⟩⟩
 ⟨some (.drain b 0),default,state ⟨source,[],[],negative,[]⟩⟩ 20 := by
 refine ⟨1,?_,?_⟩
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,TM2.stepAux,program,state,putIO,getIO]
   all_goals constructor
   all_goals first | rfl | (funext j;cases j <;> simp [state])
 · cases b <;> simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,program,state,putIO,getIO]

def drained (source negative : Bits) (b : Bool) : Store :=
 ⟨if b then [] else source,[],[],if b then negative else [],[]⟩
private theorem drain_call (source negative : Bits) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.drain b 0),default,state ⟨source,[],[],negative,[]⟩⟩
 ⟨some (.pack b default),default,state (drained source negative b)⟩
 (drainFee (if b then source else negative)) := by
 let word:=if b then source else negative
 have hr:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run word (getIO default)
 have hc:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock word (getIO default)
 refine lift M (fun _ : Fin 1=>loserSlot b) (fun _ _ _=>Subsingleton.elim _ _)
  (Label.drain b) (.pack b default) getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _=>rfl) default _ _ _ _ 0 none _ ⟨word.length+1,hr,hc.le⟩ ?_ ?_ ?_
 · intro k;fin_cases k;cases b <;> rfl
 · intro k;fin_cases k;cases b <;> rfl
 · intro k hk;cases b <;> cases k with
   | source=>first | exact (hk 0 rfl).elim | rfl
   | negative j=>cases j <;> first | exact (hk 0 rfl).elim | rfl
   | _=>rfl

private theorem pack_call (word : Bits) (b : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.pack b default),default,
 state ⟨if b then [] else word.reverse,[],[],if b then word.reverse else [],[]⟩⟩
 ⟨some .done,default,state ⟨[],[],[],[],word.reverse⟩⟩ (PaidIndexedScoreInputPack.budget word [] [] []) := by
 refine lift M (packCode b) (packCode_inj b) (Label.pack b) .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidIndexedScoreInputPack.source_exec word [] [] []) ?_ ?_ ?_
 · intro k;cases b <;> cases k <;> rfl
 · intro k;cases b <;> cases k <;> simp [packCode,state,PaidIndexedScoreInputPack.finalState,
    PaidIndexedScoreInputPack.outputSlot,PaidIndexedScoreInputPack.outputWord,selectedSlot]
 · intro k hk;cases b <;> cases k with
   | source=>first | exact (hk .target rfl).elim | rfl
   | negative j=>cases j <;> first | exact (hk .target rfl).elim | rfl
   | output=>exact (hk .output rfl).elim
   | _=>rfl

theorem neg_length (x : Frac) : (input (neg x)).length=(input x).length := by
 simp only [input,RedundantGridTable.encode,neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.length_append]
 omega

theorem abs_length (x : Frac) : (input (absFrac x)).length=(input x).length := by
 unfold absFrac VectorNormRadiusData.absFrac
 split_ifs
 · exact neg_length x
 · rfl

private theorem initial_state (x : Frac) : (initial x : Config qM)=
 ⟨some (.copy default),default,state ⟨(input x).reverse,[],[],[],[]⟩⟩ := by
 unfold initial TM2.init
 congr 1
 funext k
 cases k <;> simp [rawSlot,state]

private theorem output_state (word : Bits) : state ⟨[],[],[],[],word.reverse⟩=
 Function.update (fun _=>[]) outputSlot word.reverse := by
 funext k
 cases k <;> simp [state,outputSlot]

/-- The auxiliary run is for the actual sign machine on the sole original
codec. The returned flag is physically consumed; no branch flag is provided
as an input bank. -/
theorem source_exec (x : Frac) (time space : ℕ)
 (h : Runs M (input x) [RedundantOrder.negative x] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial x) ⟨none,default,finalState x⟩ (budget x time) := by
 let b:=RedundantOrder.negative x
 let word:=input x
 let negative:=input (neg x)
 let selected:=if b then negative else word
 have e0:=copy_call M word
 have e1:=sign_call M word b time space h
 have e2:=negative_call M x b
 have e3:=branch_call M word.reverse negative.reverse b
 have e4:=drain_call M word.reverse negative.reverse b
 have e5:=pack_call M selected b
 have hi : state ⟨if b then [] else selected.reverse,[],[],if b then selected.reverse else [],[]⟩=
  state (drained word.reverse negative.reverse b) := by cases hb:b <;> simp [selected,hb,drained]
 rw [hi] at e5
 have hf : state ⟨[],[],[],[],selected.reverse⟩=finalState x := by
  rw [output_state]
  change Function.update (fun _=>[]) outputSlot selected.reverse=_
  unfold finalState absFrac VectorNormRadiusData.absFrac
  cases hb:RedundantOrder.negative x <;> simp [selected,b,hb,negative,word]
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,state ⟨[],[],[],[],selected.reverse⟩⟩
  ⟨none,default,state ⟨[],[],[],[],selected.reverse⟩⟩ 1 := ⟨1,rfl,le_rfl⟩
 have ee:=((((e0.trans e1).trans e2).trans e3).trans e4).trans (e5.trans ed)
 rw [←initial_state, hf] at ee
 apply ee.mono
 have hd : drainFee (if b then word.reverse else negative.reverse) ≤ drainFee word+drainFee negative := by
  cases b <;> simp [drainFee]
 have hp : PaidIndexedScoreInputPack.budget selected [] [] [] ≤
  PaidIndexedScoreInputPack.budget word [] [] []+PaidIndexedScoreInputPack.budget negative [] [] [] := by
  cases hb:b <;> simp [selected,hb]
 change _ ≤ PaidWordCopy.budget word+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget word.length time+
  PaidFractionNegation.budget x+20+drainFee word+drainFee negative+
  PaidIndexedScoreInputPack.budget word [] [] []+PaidIndexedScoreInputPack.budget negative [] [] []+1
 omega

/-- Polynomial in the actual four-field stored codec length, with the fixed
sign-machine coefficient retained explicitly. -/
def sourceSize (C n : ℕ) :=
 11000*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (C*(1+n)^2)+21
def sizeBudget (C n : ℕ) := (1+n)^2+sourceSize C n+(1+n)^2

theorem budget_bound (C : ℕ) (x : Frac) :
 budget x (C*(1+(input x).length)^2) ≤ sourceSize C (input x).length := by
 have hc:=PaidWordCopy.budget_bound (input x)
 unfold budget sourceSize PaidFractionNegation.budget drainFee PaidIndexedScoreInputPack.budget
  PaidIndexedScoreInputPack.sizeBudget
 change PaidWordCopy.budget (input x)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (input x).length (C*(1+(input x).length)^2)+
  10000*(1+(input x).length)^2+20+((input x).length^2+3*(input x).length+3)+
  ((input (neg x)).length^2+3*(input (neg x)).length+3)+
  200*(1+(input x).length+0+0+0)^2+200*(1+(input (neg x)).length+0+0+0)^2+1 ≤ _
 rw [neg_length]
 nlinarith only [hc,Nat.zero_le (input x).length,Nat.zero_le ((input x).length^2)]

theorem sizeBudget_mono (C : ℕ) {m n : ℕ} (h : m ≤ n) : sizeBudget C m ≤ sizeBudget C n := by
 unfold sizeBudget sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem sizeBudget_four (C n : ℕ) :
 sizeBudget C n ≤ (11023+10050*(1+C)^2)*(1+n)^4 := by
 have hn : 1+n ≤ (1+n)^2 := by nlinarith
 have hbase : 1+n+C*(1+n)^2 ≤ (1+C)*(1+n)^2 := by nlinarith
 have hs:=Nat.pow_le_pow_left hbase 2
 have hsq : (1+n+C*(1+n)^2)^2 ≤ (1+C)^2*(1+n)^4 := by
  calc
   _ ≤ ((1+C)*(1+n)^2)^2 := hs
   _ = _ := by ring
 have h24 : (1+n)^2 ≤ (1+n)^4 := Nat.pow_le_pow_right (by omega) (by decide)
 have h14 : 1 ≤ (1+n)^4 := by
  have hp : 0 < (1+n)^4 := by positivity
  omega
 unfold sizeBudget sourceSize Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 nlinarith only [hsq,h24,h14]

theorem output (x : Frac) : finalState x outputSlot=(input (absFrac x)).reverse := by
 simp [finalState]
theorem outside (x : Frac) (k : Slot) (h:k≠outputSlot) : finalState x k=[] := by
 simp [finalState,h]

/-- One finite machine precedes all original redundant fractions. Both the
actual sign producer and the raw compiler are internally selected. -/
theorem raw_abs :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ x : Frac,Runs M (input x) (input (absFrac x))
  (coef*sizeBudget C (input x).length) (coef*sizeBudget C (input x).length) := by
 obtain ⟨statesS,C,MS,hC,hS⟩:=PaidRedundantSign.raw_negative
 have hs (x : Frac) : Runs MS (input x) [RedundantOrder.negative x]
  (C*(1+(input x).length)^2) (C*(1+(input x).length)^2) := by
  simpa only [input,RedundantGridTable.encode,PaidRedundantSign.input,List.append_assoc,
   RedundantOrder.negative_spec,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value] using hS x.num.1 x.num.2 x.den.1 x.den.2
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program MS) rawSlot outputSlot
 refine ⟨states,C,coef,M,hC,hcoef,?_⟩
 intro x
 obtain ⟨ticks,hrun,hclock⟩:=source_exec MS x _ _ (hs x)
 have hh:=hM (input x) (input (absFrac x)) ticks default hrun
 have hb:=budget_bound C x
 have hf : coef*((1+(input x).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program MS) ticks (TM2.init rawSlot (input x).reverse)+
  (1+(input (absFrac x)).length)^2) ≤ coef*sizeBudget C (input x).length := by
  apply Nat.mul_le_mul_left
  rw [abs_length]
  unfold sizeBudget
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program MS) ticks (TM2.init rawSlot (input x).reverse) ≤
   budget x (C*(1+(input x).length)^2) at hclock
  omega
 exact runs_mono hh hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAbsolute

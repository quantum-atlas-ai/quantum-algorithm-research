import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual arithmetic candidates for a later dyadic square-root step.
The entry consists of three prepared reversed banks q/a/b. A real copy and
three fixed affine-machine calls preserve q and produce 2a, 2a+1 and 2b.
This module does not compute the square-root comparison or branch, and does
not claim a sole-codec raw step. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtCandidates
inductive Slot where
 | fraction | lower | denominator | copy (k : PaidWordCopy.Slot)
 | even (which : Bool) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | odd (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (q20 q21 : ℕ) where
 | copy (l : PaidWordCopy.Label) | even (which : Bool) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q20)
 | odd (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q21) | done
 deriving DecidableEq,Fintype
instance (q20 q21 : ℕ) : Inhabited (Label q20 q21) := ⟨.copy default⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Symbol
abbrev Config (q20 q21 : ℕ) := TM2.Cfg (fun _ : Slot=>Bool) (Label q20 q21) Local
abbrev qSlot : Slot := .fraction
abbrev lowerSlot : Slot := .lower
abbrev denominatorSlot : Slot := .denominator
abbrev evenSlot : Slot := .even false Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
abbrev oddSlot : Slot := .odd Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
abbrev doubleDenominatorSlot : Slot := .even true Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot

def getCall (v : Local) := v.1
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def copyCode : PaidWordCopy.Slot→Slot
 | .source=>lowerSlot | .output=>.even false Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot | k=>.copy k
def evenCode (which : Bool) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot
 | .raw=>if which then denominatorSlot else .even false .raw | k=>.even which k
def oddCode : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot→Slot | .raw=>lowerSlot | k=>.odd k

def program {q20 q21 : ℕ}
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1))) :
 Label q20 q21→TM2.Stmt (fun _ : Slot=>Bool) (Label q20 q21) Local
 | .copy l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.even false default) getIO putIO (PaidWordCopy.program l)
 | .even which l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (evenCode which) (Label.even which)
   (if which then .done else .odd default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M20 l)
 | .odd l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt oddCode Label.odd (.even true default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M21 l)
 | .done=>.load (fun _=>default) .halt

def state (fraction lower denominator copyA even odd doubleDenominator : Bits) : Slot→Bits
 | .fraction=>fraction | .lower=>lower | .denominator=>denominator
 | .even false .raw=>copyA | .even false .output=>even
 | .odd .output=>odd | .even true .output=>doubleDenominator | _=>[]
def initial {q20 q21 : ℕ} (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Config q20 q21 :=
 ⟨some default,default,state (RedundantGridTable.encode q).reverse (natBits a).reverse (natBits b).reverse [] [] [] []⟩
def finalState (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) : Slot→Bits :=
 state (RedundantGridTable.encode q).reverse [] [] []
  (natBits (2*a)).reverse (natBits (2*a+1)).reverse (natBits (2*b)).reverse

def budget (c20 c21 a b : ℕ) := PaidWordCopy.budget (natBits a)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length (c20*(1+(natBits a).length)^3)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits a).length (c21*(1+(natBits a).length)^3)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits b).length (c20*(1+(natBits b).length)^3)+1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (S T : Slot→Bits) (data : K→Bits) (hi : ∀ k,T (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→T j=S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data=T := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

variable {q20 q21 : ℕ}
variable (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1)))
private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label q20 q21) (ret : Label q20 q21)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program M20 M21 (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (v : Local) (S T : Slot→Bits) (s t : K→Bits) (l : Λ) (last : σ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ allowance)
 (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→T j=S j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21) ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp M (program M20 M21) hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
 have hf:=frame_eq code hinj S T t hT hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

private theorem copyCode_inj : Function.Injective copyCode := by
 intro a b h;cases a <;> cases b <;> simp_all [copyCode,lowerSlot]
private theorem evenCode_inj (which : Bool) : Function.Injective (evenCode which) := by
 intro a b h;cases which <;> cases a <;> cases b <;> simp_all [evenCode,denominatorSlot]
private theorem oddCode_inj : Function.Injective oddCode := by
 intro a b h;cases a <;> cases b <;> simp_all [oddCode,lowerSlot]

private theorem copy_call (fraction : Bits) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21)
  ⟨some (.copy default),default,state fraction (natBits a).reverse (natBits b).reverse [] [] [] []⟩
  ⟨some (.even false default),default,state fraction (natBits a).reverse (natBits b).reverse (natBits a).reverse [] [] []⟩
  (PaidWordCopy.budget (natBits a)) := by
 refine lift M20 M21 copyCode copyCode_inj Label.copy (.even false default) getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidWordCopy.program (fun _=>rfl)
  default _ _ _ _ default default _ (PaidWordCopy.source_exec (natBits a)) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro j hj;cases j with
   | even which k=>cases which <;> cases k <;> first | rfl | exact (hj .output rfl).elim
   | odd k=>cases k <;> rfl
   | _=>rfl

private theorem even_call (which : Bool) (fraction lower denominator even odd : Bits)
 (n result time space : ℕ) (h : Runs M20 (natBits n) (natBits result) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21)
  ⟨some (.even which default),default,
   if which then state fraction lower (natBits n).reverse [] even odd []
   else state fraction lower denominator (natBits n).reverse [] odd []⟩
  ⟨some (if which then .done else .odd default),default,
   if which then state fraction lower [] [] even odd (natBits result).reverse
   else state fraction lower denominator [] (natBits result).reverse odd []⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits n).length time) := by
 have e:=Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M20 (natBits n) (natBits result) time space h
 refine lift M20 M21 (evenCode which) (evenCode_inj which) (Label.even which)
  (if which then .done else .odd default) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M20) (fun _=>rfl)
  default _ _ _ _ default default _ e ?_ ?_ ?_
 · intro k;cases which <;> cases k <;> rfl
 · intro k;cases which <;> cases k <;> rfl
 · intro j hj;cases which <;> cases j with
   | even w k=>cases w <;> cases k <;> first | rfl | exact (hj .raw rfl).elim | exact (hj .output rfl).elim
   | odd k=>cases k <;> rfl
   | _=>first | rfl | exact (hj .raw rfl).elim

private theorem odd_call (fraction denominator even : Bits)
 (n result time space : ℕ) (h : Runs M21 (natBits n) (natBits result) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21)
  ⟨some (.odd default),default,state fraction (natBits n).reverse denominator [] even [] []⟩
  ⟨some (.even true default),default,state fraction [] denominator [] even (natBits result).reverse []⟩
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits n).length time) := by
 refine lift M20 M21 oddCode oddCode_inj Label.odd (.even true default) getCall putCall
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M21) (fun _=>rfl)
  default _ _ _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M21 (natBits n) (natBits result) time space h) ?_ ?_ ?_
 · intro k;cases k <;> rfl
 · intro k;cases k <;> rfl
 · intro j hj;cases j with
   | odd k=>cases k <;> first | rfl | exact (hj .raw rfl).elim | exact (hj .output rfl).elim
   | even w k=>cases w <;> cases k <;> rfl
   | _=>first | rfl | exact (hj .raw rfl).elim

/-- Generic actual execution, consuming only the three prepared source banks. -/
theorem source_exec (c20 c21 : ℕ)
 (h20 : ∀ n,Runs M20 (natBits n) (natBits (2*n)) (c20*(1+(natBits n).length)^3) (c20*(1+(natBits n).length)^3))
 (h21 : ∀ n,Runs M21 (natBits n) (natBits (2*n+1)) (c21*(1+(natBits n).length)^3) (c21*(1+(natBits n).length)^3))
 (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21) (initial q a b)
  ⟨none,default,finalState q a b⟩ (budget c20 c21 a b) := by
 let fraction:=(RedundantGridTable.encode q).reverse
 have e0:=copy_call M20 M21 fraction a b
 have e1:=even_call M20 M21 false fraction (natBits a).reverse (natBits b).reverse [] [] a (2*a) _ _ (h20 a)
 have e2:=odd_call M20 M21 fraction (natBits b).reverse (natBits (2*a)).reverse a (2*a+1) _ _ (h21 a)
 have e3:=even_call M20 M21 true fraction [] [] (natBits (2*a)).reverse (natBits (2*a+1)).reverse b (2*b) _ _ (h20 b)
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21) ⟨some .done,default,finalState q a b⟩
  ⟨none,default,finalState q a b⟩ 1 := ⟨1,rfl,le_rfl⟩
 exact (((e0.trans e1).trans e2).trans e3).trans ed

/-- The fixed affine children are chosen internally before every q/a/b.
This prepared-bank prefix does not claim the remaining comparison or step. -/
theorem actual_source :
 ∃ (q20 q21 c20 c21 : ℕ)
 (M20 : TM0.Machine Symbol (Fin (q20+1))) (M21 : TM0.Machine Symbol (Fin (q21+1))),
 0<c20 ∧ 0<c21 ∧ ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ),
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M20 M21) (initial q a b) ⟨none,default,finalState q a b⟩ (budget c20 c21 a b) := by
 obtain ⟨q20,c20,M20,hc20,h20⟩:=PaidNaturalAffine.raw_affine 2 0
 obtain ⟨q21,c21,M21,hc21,h21⟩:=PaidNaturalAffine.raw_affine 2 1
 simp only [Nat.add_zero] at h20
 exact ⟨q20,q21,c20,c21,M20,M21,hc20,hc21,source_exec M20 M21 c20 c21 h20 h21⟩

theorem q_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b qSlot=(RedundantGridTable.encode q).reverse := rfl
theorem even_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b evenSlot=(natBits (2*a)).reverse := rfl
theorem odd_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b oddSlot=(natBits (2*a+1)).reverse := rfl
theorem denominator_output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 finalState q a b doubleDenominatorSlot=(natBits (2*b)).reverse := rfl

def preparedWidth (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :=
 (RedundantGridTable.encode q).length+(natBits a).length+(natBits b).length
def sizeBudget (c20 c21 n : ℕ) := 100*(1+n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c20*(1+n)^3)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c21*(1+n)^3)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c20*(1+n)^3)+1

private theorem raw_budget_mono {m n t u : ℕ} (hm : m ≤ n) (ht : t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem budget_bound (c20 c21 : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 budget c20 c21 a b ≤ sizeBudget c20 c21 (preparedWidth q a b) := by
 let n:=preparedWidth q a b
 have ha : (natBits a).length ≤ n:=by unfold n preparedWidth;omega
 have hb : (natBits b).length ≤ n:=by unfold n preparedWidth;omega
 have hap:=Nat.pow_le_pow_left (Nat.add_le_add_left ha 1) 3
 have hbp:=Nat.pow_le_pow_left (Nat.add_le_add_left hb 1) 3
 have hc:PaidWordCopy.budget (natBits a) ≤ 100*(1+n)^2 :=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100
   (Nat.pow_le_pow_left (Nat.add_le_add_left ha 1) 2))
 have h20a:=raw_budget_mono ha (Nat.mul_le_mul_left c20 hap)
 have h21a:=raw_budget_mono ha (Nat.mul_le_mul_left c21 hap)
 have h20b:=raw_budget_mono hb (Nat.mul_le_mul_left c20 hbp)
 unfold budget sizeBudget
 change _ ≤ 100*(1+n)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c20*(1+n)^3)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c21*(1+n)^3)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (c20*(1+n)^3)+1
 omega

theorem sizeBudget_mono (c20 c21 : ℕ) {m n : ℕ} (hm : m ≤ n) :
 sizeBudget c20 c21 m ≤ sizeBudget c20 c21 n := by
 unfold sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem initial_state (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a b : ℕ) :
 (initial (q20:=q20) (q21:=q21) q a b).stk=
 Function.update (Function.update (Function.update (fun _=>[]) qSlot (RedundantGridTable.encode q).reverse)
  lowerSlot (natBits a).reverse) denominatorSlot (natBits b).reverse := by
 funext k
 cases k with
 | even w j=>cases w <;> cases j <;> simp [initial,state,qSlot,lowerSlot,denominatorSlot]
 | odd j=>cases j <;> simp [initial,state,qSlot,lowerSlot,denominatorSlot]
 | _=>simp [initial,state,qSlot,lowerSlot,denominatorSlot]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtCandidates

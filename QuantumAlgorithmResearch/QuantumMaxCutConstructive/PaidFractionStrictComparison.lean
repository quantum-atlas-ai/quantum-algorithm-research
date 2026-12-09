import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Strict comparison from the eight original natural fields. The actual
subtraction output is read by the sign machine, including negative denominators and zero numerators.
The raw wrapper pays to clear the entire returned arithmetic ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Slot where
 | front (k : PaidGaussianInput.Slot)
 | sub (k : PaidFractionSubtraction.Slot)
 | sign (k : PaidRedundantSign.Slot)
 deriving DecidableEq, Fintype
inductive Label where
 | front (l : PaidGaussianInput.Label)
 | sub (l : PaidFractionSubtraction.Label)
 | sign (l : PaidRedundantSign.Label)
 | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.front default⟩
noncomputable instance : Fintype PaidRedundantSign.Local := Fintype.ofFinite _
noncomputable instance : Fintype PaidGaussianInput.Local := Fintype.ofFinite _
noncomputable instance : Fintype PaidFractionSubtraction.Local := Fintype.ofFinite _
structure Local where
 front : PaidGaussianInput.Local
 sub : PaidFractionSubtraction.Local
 sign : PaidRedundantSign.Local
 deriving Inhabited
noncomputable instance : Fintype Local :=
 Fintype.ofInjective (fun v : Local=>(v.front,v.sub,v.sign)) (by
  intro a b h
  cases a
  cases b
  simpa only [Prod.mk.injEq,Local.mk.injEq] using h)
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .front PaidGaussianInput.rawSlot
abbrev outputSlot : Slot := .sign .output
def subCode (k : PaidFractionSubtraction.Slot) : Slot :=
 if k=PaidFractionSubtraction.sourceXSlot then .front PaidGaussianInput.realSlot
 else if k=PaidFractionSubtraction.sourceYSlot then .front PaidGaussianInput.imagSlot else .sub k
def signCode (k : PaidRedundantSign.Slot) : Slot :=
 if k=.raw then subCode PaidFractionSubtraction.outputSlot else .sign k
theorem subCode_injective : Function.Injective subCode := by
 intro a b h
 simp only [subCode] at h
 split_ifs at h <;> simp_all
theorem signCode_injective : Function.Injective signCode := by
 intro a b h
 simp only [signCode] at h
 split_ifs at h <;> simp_all [subCode,PaidFractionSubtraction.outputSlot,
   PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot]
def getFront (v : Local) := v.front
def putFront (v : Local) (w : PaidGaussianInput.Local) : Local := {v with front:=w}
def getSub (v : Local) := v.sub
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := {v with sub:=w}
def getSign (v : Local) := v.sign
def putSign (v : Local) (w : PaidRedundantSign.Local) : Local := {v with sign:=w}
def program : Label → TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.sub default) getFront putFront (PaidGaussianInput.program l)
 | .sub l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt subCode Label.sub (.sign default) getSub putSub (PaidFractionSubtraction.program l)
 | .sign l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt signCode Label.sign .done getSign putSign (PaidRedundantSign.program l)
 | .done => .load (fun _=>default) .halt
def input (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := RedundantGridTable.encode x++RedundantGridTable.encode y
def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config := TM2.init rawSlot (input x y).reverse
noncomputable def afterFront (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.front (initial x y).stk (PaidGaussianInput.finalState (x,y))
noncomputable def afterSub (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame subCode (afterFront x y) (PaidFractionSubtraction.finalState x y)
def signFinal (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidRedundantSign.Slot→Bits :=
 PaidRedundantSign.state [] [] [] (PaidRedundantSign.operands [] [] [] []) [] [RedundantOrder.lt x y]
noncomputable def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame signCode (afterSub x y) (signFinal x y)
def signBudget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ := 1000*(1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).length)^2
def budget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
 PaidGaussianInput.budget (x,y)+PaidFractionSubtraction.budget x y+signBudget x y+1

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
    (hs : ∀ v,put v (get v)=v) (P : Λ → TM2.Stmt (fun _ : K=>Bool) Λ σ)
    (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S : Slot→Bits) (a b : K→Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get v,a⟩ ⟨none,last,b⟩ B)
    (hS : ∀ k,S (code k)=a k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),v,S⟩
      ⟨some ret,put v last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b⟩ B := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
   (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
   (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
   hg hp P program hcode v ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,
     Option.getD_none,hs,hi] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

theorem afterFront_at (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidGaussianInput.Slot) :
 afterFront x y (.front k)=PaidGaussianInput.finalState (x,y) k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at Slot.front _ _ (fun _ _ h=>Slot.front.inj h) k
theorem afterFront_sub (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionSubtraction.Slot) :
 afterFront x y (.sub k)=[] := by
 rw [afterFront,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.front _ _ _ (by intro j h;cases h)]
 simp [initial,TM2.init,rawSlot]
theorem afterFront_sign (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidRedundantSign.Slot) :
 afterFront x y (.sign k)=[] := by
 rw [afterFront,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.front _ _ _ (by intro j h;cases h)]
 simp [initial,TM2.init,rawSlot]
theorem sub_input (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionSubtraction.Slot) :
 afterFront x y (subCode k)=(PaidFractionSubtraction.initial x y).stk k := by
 by_cases hx:k=PaidFractionSubtraction.sourceXSlot
 · subst k
   simpa [subCode,PaidFractionSubtraction.initial,PaidFractionSubtraction.sourceXSlot,
     PaidFractionSubtraction.state] using
     (afterFront_at x y PaidGaussianInput.realSlot).trans (PaidGaussianInput.real_output (x,y))
 by_cases hy:k=PaidFractionSubtraction.sourceYSlot
 · subst k
   simpa [subCode,PaidFractionSubtraction.initial,PaidFractionSubtraction.sourceXSlot,
     PaidFractionSubtraction.sourceYSlot,PaidFractionSubtraction.state,PaidFractionNegation.initial,
     PaidFractionNegation.state] using
     (afterFront_at x y PaidGaussianInput.imagSlot).trans (PaidGaussianInput.imag_output (x,y))
 rw [subCode,if_neg hx,if_neg hy,afterFront_sub]
 cases k with
 | source => exact (hx rfl).elim
 | negation k => cases k <;> simp_all [PaidFractionSubtraction.initial,PaidFractionSubtraction.state,
     PaidFractionNegation.initial,PaidFractionNegation.state,PaidFractionSubtraction.sourceYSlot]
 | addition k => rfl
 | restore | staging | first | temp => rfl

theorem afterSub_sign (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidRedundantSign.Slot) :
 afterSub x y (.sign k)=[] := by
 rw [afterSub,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside subCode _ _ _ (by
   intro j h
   simp only [subCode] at h
   split_ifs at h)]
 exact afterFront_sign x y k
theorem sign_input (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidRedundantSign.Slot) :
 afterSub x y (signCode k)=
   (TM2.init PaidRedundantSign.Slot.raw (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse :
     PaidRedundantSign.Config).stk k := by
 by_cases hk:k=.raw
 · subst k
   rw [signCode,if_pos rfl,afterSub,
     Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at subCode _ _ subCode_injective PaidFractionSubtraction.outputSlot,
     PaidFractionSubtraction.output]
   rfl
 · rw [signCode,if_neg hk,afterSub_sign]
   simp [TM2.init,hk]

theorem sign_source (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidRedundantSign.program
  (TM2.init PaidRedundantSign.Slot.raw (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse)
  ⟨none,default,signFinal x y⟩ (signBudget x y) := by
 simpa only [PaidRedundantSign.input,RedundantGridTable.encode,List.append_assoc,
   signFinal,signBudget,RedundantOrder.lt,RedundantOrder.negative] using
   PaidRedundantSign.source_exec (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).num.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).num.2
     (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).den.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y).den.2

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y) ⟨none,default,finalState x y⟩ (budget x y) := by
 have e0:=lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.sub default)
   getFront putFront (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
   PaidGaussianInput.program (fun _=>rfl) default (initial x y).stk
   (PaidGaussianInput.initial (x,y)).stk (PaidGaussianInput.finalState (x,y))
   default default _ (PaidGaussianInput.source_exec (x,y)) (by
     intro k
     cases k <;> simp [initial,input,TM2.init,rawSlot,PaidGaussianInput.initial,
       PaidGaussianInput.input,GaussianCodec.encode,PaidGaussianInput.rawSlot])
 have e1:=lift subCode subCode_injective Label.sub (.sign default)
   getSub putSub (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
   PaidFractionSubtraction.program (fun _=>rfl) default (afterFront x y)
   (PaidFractionSubtraction.initial x y).stk (PaidFractionSubtraction.finalState x y)
   default default _ (PaidFractionSubtraction.source_exec x y) (sub_input x y)
 have e2:=lift signCode signCode_injective Label.sign .done
   getSign putSign (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
   PaidRedundantSign.program (fun _=>rfl) default (afterSub x y)
   (TM2.init PaidRedundantSign.Slot.raw (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse :
     PaidRedundantSign.Config).stk (signFinal x y)
   default default _ (sign_source x y) (sign_input x y)
 have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState x y⟩
   ⟨none,default,finalState x y⟩ 1 := ⟨1,rfl,le_rfl⟩
 have hlabel : (default : Label) = .front default := rfl
 simpa only [initial,afterFront,afterSub,finalState,putFront,putSub,putSign,budget,TM2.init,hlabel]
   using ((e0.trans e1).trans e2).trans ed

theorem output (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState x y outputSlot=
 [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)] := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at signCode (afterSub x y) (signFinal x y)
   signCode_injective PaidRedundantSign.Slot.output
 simpa only [signCode,show PaidRedundantSign.Slot.output≠.raw from by decide,ite_false,
   outputSlot,finalState,signFinal,PaidRedundantSign.state,RedundantOrder.lt_spec] using h

def sourceSize (n : ℕ) : ℕ :=
 10000*(1+n)^2+PaidFractionSubtraction.inputBudget n n+1000*(16*n+29)^2+1
theorem budget_bound (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : budget x y ≤ sourceSize (input x y).length := by
 have hb:=GaussianCodec.encode_bound (x,y)
 have hs:=PaidFractionSubtraction.budget_bound hb.1 hb.2
 change PaidFractionSubtraction.budget x y ≤
   PaidFractionSubtraction.inputBudget (input x y).length (input x y).length at hs
 have hl:=RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound hb.1 hb.2)
 change (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).length≤8*((input x y).length+(input x y).length+2)+12 at hl
 have hh : 1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).length≤16*(input x y).length+29 := by omega
 have hp:=Nat.pow_le_pow_left hh 2
 change 10000*(1+(input x y).length)^2+PaidFractionSubtraction.budget x y+
   1000*(1+(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).length)^2+1≤_
 dsimp only [sourceSize]
 omega
theorem sourceSize_cubic (n : ℕ) : sourceSize n≤1000000000000000*(1+n)^3 := by
 dsimp [sourceSize,PaidFractionSubtraction.inputBudget]
 ring_nf
 omega

def sizeBudget (n : ℕ) : ℕ :=
 (1+n)^2+(sourceSize n+160+
 Fintype.card Slot*((n+sourceSize n)^2+3*(n+sourceSize n)+3)+2)+4
theorem raw_budget_bound (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidResidualCompiler.rawBudget (K:=Slot) (input x y) [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)] (budget x y)
 ≤ sizeBudget (input x y).length := by
 have h:=budget_bound x y
 have hsum: (input x y).length+budget x y≤(input x y).length+sourceSize (input x y).length := by omega
 have hp:=Nat.pow_le_pow_left hsum 2
 dsimp [PaidResidualCompiler.rawBudget,PaidResidualCompiler.sourceBudget,sizeBudget]
 gcongr

theorem raw_compare_explicit :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac, Runs M (input x y) [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]
  (coef*sizeBudget (input x y).length) (coef*sizeBudget (input x y).length) := by
 obtain ⟨q,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 refine ⟨q,C,M,hC,?_⟩
 intro x y
 have h:=hM (input x y) [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)] (budget x y) default (finalState x y)
   (source_exec x y) (by simpa only [List.reverse_singleton] using output x y)
 exact runs_mono h (Nat.mul_le_mul_left C (raw_budget_bound x y))
   (Nat.mul_le_mul_left C (raw_budget_bound x y))

def resourceCoefficient : ℕ :=
 1000000000000000+167+Fintype.card Slot*
 ((1000000000000000+1)^2+3*(1000000000000000+1)+3)
theorem resourceCoefficient_pos : 0<resourceCoefficient := by
 unfold resourceCoefficient
 positivity
theorem sizeBudget_six (n : ℕ) : sizeBudget n ≤ resourceCoefficient*(1+n)^6 := by
 have hc:=sourceSize_cubic n
 have hn3 : n≤(1+n)^3 := by ring_nf; omega
 have ht26 : (1+n)^2≤(1+n)^6 := Nat.pow_le_pow_right (by omega) (by decide)
 have ht36 : (1+n)^3≤(1+n)^6 := Nat.pow_le_pow_right (by omega) (by decide)
 have hpos : 0<(1+n)^6 := by positivity
 have ht6 : 1≤(1+n)^6 := hpos
 have hm6:=hc.trans (Nat.mul_le_mul_left 1000000000000000 ht36)
 have hsum : n+sourceSize n≤(1000000000000000+1)*(1+n)^3 := by omega
 have hsum6:=hsum.trans (Nat.mul_le_mul_left (1000000000000000+1) ht36)
 have hsquare : (n+sourceSize n)^2≤(1000000000000000+1)^2*(1+n)^6 := by
  calc
   _≤((1000000000000000+1)*(1+n)^3)^2 := Nat.pow_le_pow_left hsum 2
   _=(1000000000000000+1)^2*(1+n)^6 := by ring
 calc
  sizeBudget n=(1+n)^2+sourceSize n+166+
   Fintype.card Slot*((n+sourceSize n)^2+3*(n+sourceSize n)+3) := by unfold sizeBudget; ring
  _≤(1+n)^6+1000000000000000*(1+n)^6+166*(1+n)^6+
   Fintype.card Slot*((1000000000000000+1)^2*(1+n)^6+
     3*((1000000000000000+1)*(1+n)^6)+3*(1+n)^6) := by
    gcongr
    all_goals omega
  _=resourceCoefficient*(1+n)^6 := by unfold resourceCoefficient; ring

/-- A single fixed machine performs strict comparison on the original codecs.
Negative denominators and cancellation zeros retain their original fields;
ties return false. The existing nonzero-denominator invariant is retained. -/
theorem raw_compare :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac, Runs M (RedundantGridTable.encode x++RedundantGridTable.encode y)
  [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y)]
  (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6)
  (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6) := by
 obtain ⟨q,C,M,hC,hM⟩:=raw_compare_explicit
 refine ⟨q,C*resourceCoefficient,M,Nat.mul_pos hC resourceCoefficient_pos,?_⟩
 intro x y
 have h:=Nat.mul_le_mul_left C (sizeBudget_six (input x y).length)
 rw [←Nat.mul_assoc] at h
 exact runs_mono (hM x y) h h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison

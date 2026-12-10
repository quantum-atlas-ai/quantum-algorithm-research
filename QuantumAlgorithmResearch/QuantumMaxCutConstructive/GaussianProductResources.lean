import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The intrinsic Gaussian product and a real handoff to one Gaussian word.
Every honest source residue is subsequently drained by the residual compiler.
Neither an intermediate product nor a subroutine run is an input. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley
inductive Slot where
 | product (k : PaidGaussianProduct.Slot)
 | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 deriving DecidableEq,Fintype
inductive Label where
 | product (l : PaidGaussianProduct.Label)
 | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
 | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.product default⟩
abbrev Local := PaidGaussianProduct.Local × Symbol
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev rawSlot : Slot := .product PaidGaussianProduct.rawSlot
abbrev outputSlot : Slot := .handoff .input

def getProduct (v : Local) := v.1
def putProduct (v : Local) (w : PaidGaussianProduct.Local) : Local := (w,v.2)
def getIO (v : Local) := v.2
def putIO (v : Local) (w : Symbol) : Local := (v.1,w)
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot→Slot
 | .first=>.product PaidGaussianProduct.realSlot
 | .second=>.product PaidGaussianProduct.imagSlot
 | k=>.handoff k

def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .product l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.product Label.product (.handoff default)
   getProduct putProduct (PaidGaussianProduct.program l)
 | .handoff l=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff .done getIO putIO
   (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done=>.load (fun _=>default) .halt

def initial (z w : Gaussian) : Config := TM2.init rawSlot (SchmidtWedgeData.productInput z w).reverse
def productState (z w : Gaussian) : Slot→Bits
 | .product k=>PaidGaussianProduct.finalState z w k | _=>[]
noncomputable def finalState (z w : Gaussian) : Slot→Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handoffCode (productState z w)
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] []
   ((RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse++
    (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse))
def handoffBudget (z w : Gaussian) := PaidFractionMultiplicationAdditionHandoff.handoffBudget
 (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse
 (RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse
def budget (z w : Gaussian) := PaidGaussianProduct.budget z w+handoffBudget z w+1

def sourceCoefficient : ℕ := 10000000001000000

private theorem frame_eq {K : Type} [DecidableEq K] (code : K→Slot) (hinj : Function.Injective code)
 (X Y : Slot→Bits) (data : K→Bits) (hi : ∀ k,Y (code k)=data k)
 (ho : ∀ j,(∀ k,code k≠j)→Y j=X j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X data=Y := by
 classical
 funext j
 by_cases hj:∃ k,code k=j
 · obtain ⟨k,rfl⟩:=hj;rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k,hi]
 · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code X data j (by simpa using hj)]
   exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
 (code : K→Slot) (hinj : Function.Injective code) (labels : Λ→Label) (ret : Label)
 (get : Local→σ) (put : Local→σ→Local)
 (hg : ∀ v w,get (put v w)=w) (hp : ∀ v w z,put (put v w) z=put v z)
 (hs : ∀ v,put v (get v)=v) (M : Λ→TM2.Stmt (fun _ : K=>Bool) Λ σ)
 (hcode : ∀ l,program (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
 (X Y : Slot→Bits) (s t : K→Bits) (l : Λ) (allowance : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l,get default,s⟩ ⟨none,get default,t⟩ allowance)
 (hX : ∀ k,X (code k)=s k) (hY : ∀ k,Y (code k)=t k)
 (hout : ∀ j,(∀ k,code k≠j)→Y j=X j) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l),default,X⟩ ⟨some ret,default,Y⟩ allowance := by
 obtain ⟨ticks,hr,hc⟩:=e
 obtain ⟨hR,hC⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code X)
  (fun data k=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code X data hinj k)
  (fun data k bits=>Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code X data hinj k bits)
  hg hp M program hcode default ticks _ _ hr
 have hi:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code X s hinj hX
 have hf:=frame_eq code hinj X Y t hY hout
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc


private theorem handoffCode_inj : Function.Injective handoffCode := by
 intro a b h
 cases a <;> cases b <;> simp_all [handoffCode,PaidGaussianProduct.realSlot,PaidGaussianProduct.imagSlot]

private theorem product_call (z w : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z w) ⟨some (.handoff default),default,productState z w⟩
  (PaidGaussianProduct.budget z w) := by
 refine lift Slot.product (fun _ _ h=>Slot.product.inj h) Label.product (.handoff default)
  getProduct putProduct (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidGaussianProduct.program (fun _=>rfl) _ _ _ _ default _ (PaidGaussianProduct.source_exec z w) ?_ ?_ ?_
 · intro k
   by_cases hk : k = PaidGaussianProduct.inputSlot
   · subst k
     simp [rawSlot]
   · simp [rawSlot,hk]
 · intro k;rfl
 · intro k hk;cases k with
   | product j=>exact (hk j rfl).elim
   | handoff j=>simp [productState,rawSlot]

private theorem handoff_input (T : PaidGaussianProduct.Slot → Bits) (a b : Bits)
 (ha : T PaidGaussianProduct.realSlot = a.reverse)
 (hb : T PaidGaussianProduct.imagSlot = b.reverse) :
 ∀ k, (fun j : Slot => match j with | .product l => T l | _ => []) (handoffCode k) =
  PaidFractionMultiplicationAdditionHandoff.state a.reverse b.reverse [] [] [] k := by
 intro k
 cases k <;> simp [handoffCode,PaidFractionMultiplicationAdditionHandoff.state,ha,hb]

private theorem handoff_call (z w : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.handoff default),default,productState z w⟩
  ⟨some .done,default,finalState z w⟩ (handoffBudget z w) := by
 refine lift handoffCode handoffCode_inj Label.handoff .done getIO putIO
  (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
  PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl) _ _ _ _ default _
  (PaidFractionMultiplicationAdditionHandoff.source_exec
   (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse
   (RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse) ?_ ?_ ?_
 · exact handoff_input (PaidGaussianProduct.finalState z w)
    (RedundantGridTable.encode (SchmidtWedgeData.product z w).1)
    (RedundantGridTable.encode (SchmidtWedgeData.product z w).2)
    (PaidGaussianProduct.real_output z w) (PaidGaussianProduct.imag_output z w)
 · intro k
   exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at handoffCode (productState z w) _ handoffCode_inj k
 · intro k hk
   exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside handoffCode (productState z w) _ k hk

theorem source_exec (z w : Gaussian) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z w) ⟨none,default,finalState z w⟩ (budget z w) := by
 have ed:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState z w⟩ ⟨none,default,finalState z w⟩ 1:=⟨1,rfl,le_rfl⟩
 exact ((product_call z w).trans (handoff_call z w)).trans ed

theorem output (z w : Gaussian) : finalState z w outputSlot=(GaussianCodec.encode (SchmidtWedgeData.product z w)).reverse := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at handoffCode (productState z w)
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] []
   ((RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse++
    (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse)) handoffCode_inj .input
 simpa only [finalState,handoffCode,outputSlot,PaidFractionMultiplicationAdditionHandoff.state,GaussianCodec.encode,List.reverse_append] using h

theorem budget_bound (z w : Gaussian) : budget z w ≤ sourceCoefficient*(1+(SchmidtWedgeData.productInput z w).length)^3 := by
 let n:=(SchmidtWedgeData.productInput z w).length
 obtain ⟨hz,hw⟩:=SchmidtWedgeData.productInput_bound z w
 have hb:PaidGaussianProduct.budget z w ≤ 10000000000000000*(1+n)^3:=
  (PaidGaussianProduct.budget_bound hz hw).trans (PaidGaussianProduct.inputBudget_cubic n)
 have ho:=SchmidtWedgeData.product_output_length z w
 have hr:(RedundantGridTable.encode (SchmidtWedgeData.product z w).1).length ≤ 64*n+88:=by
  simp only [GaussianCodec.encode,List.length_append] at ho
  omega
 have hi:(RedundantGridTable.encode (SchmidtWedgeData.product z w).2).length ≤ 64*n+88:=by
  simp only [GaussianCodec.encode,List.length_append] at ho
  omega
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (RedundantGridTable.encode (SchmidtWedgeData.product z w).1).reverse
  (RedundantGridTable.encode (SchmidtWedgeData.product z w).2).reverse
  (by simpa only [List.length_reverse] using hr) (by simpa only [List.length_reverse] using hi)
 have hq:1+(64*n+88) ≤ 89*(1+n):=by omega
 have hpow:=Nat.pow_le_pow_left hq 2
 have h23:(1+n)^2 ≤ (1+n)^3:=Nat.pow_le_pow_right (by omega) (by decide:2 ≤ 3)
 have h1:1 ≤ (1+n)^3:=Nat.one_le_pow _ _ (by omega)
 unfold budget sourceCoefficient
 change PaidGaussianProduct.budget z w+handoffBudget z w+1 ≤ 10000000001000000*(1+n)^3
 change handoffBudget z w ≤ 100*(1+(64*n+88))^2 at hh
 nlinarith only [hb,hh,hpow,h23,h1]

def rawCoefficient (R D : ℕ) : ℕ :=
  1 + D + 41 * 201 ^ 2 + R * ((D + 1) ^ 2 + 3 * (D + 1) + 3) + 2
theorem residual_budget_bound {K : Type} [Fintype K] (input output : Bits) (B D : ℕ)
    (ho : output.length ≤ 160 * input.length + 200)
    (hb : B ≤ D * (1 + input.length) ^ 3) :
    PaidResidualCompiler.rawBudget (K := K) input output B ≤
      rawCoefficient (Fintype.card K) D * (1 + input.length) ^ 6 := by
  let u := 1 + input.length
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h13 : u ≤ u ^ 3 := by simpa using (Nat.pow_le_pow_right hu (by decide : 1 ≤ 3))
  have h26 : u ^ 2 ≤ u ^ 6 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 6)
  have h36 : u ^ 3 ≤ u ^ 6 := Nat.pow_le_pow_right hu (by decide : 3 ≤ 6)
  have h16 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have hb' : B ≤ D * u ^ 6 := hb.trans (Nat.mul_le_mul_left D h36)
  have hw : input.length + B ≤ (D + 1) * u ^ 3 := by dsimp [u] at *; nlinarith only [hb, h13]
  have hws := Nat.mul_le_mul hw hw
  have hws' : (input.length + B) ^ 2 ≤ (D + 1) ^ 2 * u ^ 6 := by
    calc
      _ = (input.length + B) * (input.length + B) := by ring
      _ ≤ ((D + 1) * u ^ 3) * ((D + 1) * u ^ 3) := hws
      _ = _ := by ring
  have hw' : input.length + B ≤ (D + 1) * u ^ 6 := hw.trans (Nat.mul_le_mul_left _ h36)
  have hot : 1 + output.length ≤ 201 * u := by dsimp [u]; omega
  have hos := Nat.mul_le_mul hot hot
  have hos' : (1 + output.length) ^ 2 ≤ 201 ^ 2 * u ^ 6 := by
    have h : (1 + output.length) ^ 2 ≤ 201 ^ 2 * u ^ 2 := by nlinarith only [hos]
    exact h.trans (Nat.mul_le_mul_left _ h26)
  have hc : (input.length + B) ^ 2 + 3 * (input.length + B) + 3 ≤
      ((D + 1) ^ 2 + 3 * (D + 1) + 3) * u ^ 6 := by
    nlinarith only [hws', hw', h16]
  have hcm := Nat.mul_le_mul_left (Fintype.card K) hc
  unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
  change u ^ 2 + (B + 40 * (1 + output.length) ^ 2 +
    Fintype.card K * ((input.length + B) ^ 2 + 3 * (input.length + B) + 3) + 2) +
    (1 + output.length) ^ 2 ≤
      (1 + D + 41 * 201 ^ 2 + Fintype.card K * ((D + 1) ^ 2 + 3 * (D + 1) + 3) + 2) * u ^ 6
  nlinarith only [h26, hb', hos', hcm, h16]


/-- The real intrinsic source and real handoff are fixed before both inputs.
Residual compilation physically clears every source and arithmetic bank. -/
theorem raw_product :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ z w : Gaussian,Runs M (SchmidtWedgeData.productInput z w) (GaussianCodec.encode (SchmidtWedgeData.product z w))
  (coef*(1+(SchmidtWedgeData.productInput z w).length)^6)
  (coef*(1+(SchmidtWedgeData.productInput z w).length)^6) := by
 obtain ⟨states,M,C,hC,hM⟩:=PaidResidualCompiler.raw_residual_compiler program rawSlot outputSlot
 let R:=Fintype.card Slot
 let H:=C*rawCoefficient R sourceCoefficient
 refine ⟨states,H,M,Nat.mul_pos hC (by dsimp [rawCoefficient];omega),?_⟩
 intro z w
 have he:=source_exec z w
 have hr:=hM (SchmidtWedgeData.productInput z w) (GaussianCodec.encode (SchmidtWedgeData.product z w))
  (budget z w) default (finalState z w) he (output z w)
 have ho:(GaussianCodec.encode (SchmidtWedgeData.product z w)).length ≤ 160*(SchmidtWedgeData.productInput z w).length+200:=by
  have h:=SchmidtWedgeData.product_output_length z w
  omega
 have hf:=Nat.mul_le_mul_left C (residual_budget_bound (K:=Slot) _ _ _ sourceCoefficient ho (budget_bound z w))
 have hc:C*(rawCoefficient R sourceCoefficient*(1+(SchmidtWedgeData.productInput z w).length)^6)=
  H*(1+(SchmidtWedgeData.productInput z w).length)^6:=by dsimp [H];ring
 exact runs_mono hr (hf.trans_eq hc) (hf.trans_eq hc)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianProductResources

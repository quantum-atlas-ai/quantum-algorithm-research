import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Two actual Gaussian products and two actual fraction subtractions.
Every child workspace remains in the ledger for the parent's paid cleanup. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtWedge
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev G := RedundantCayley.Gaussian
abbrev Front := PaidMatrixPrefixInput.Slot
abbrev Pack := PaidIndexedScoreInputPack.Slot
abbrev Product := PaidGaussianProduct.Slot
abbrev Sub := PaidFractionSubtraction.Slot
abbrev Join := PaidFractionMultiplicationAdditionHandoff.Slot
inductive Slot where
 | front (k : Front) | pack (which : Bool) (k : Pack)
 | product (which : Bool) (k : Product) | sub (which : Bool) (k : Sub)
 | join (k : Join) | output
 deriving DecidableEq,Fintype
inductive Label where
 | front (l : PaidMatrixPrefixInput.Label)
 | pack (which : Bool) (l : PaidIndexedScoreInputPack.Label)
 | product (which : Bool) (l : PaidGaussianProduct.Label)
 | sub (which : Bool) (l : PaidFractionSubtraction.Label)
 | join (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.front default⟩
structure Local where
 front : PaidMatrixPrefixInput.Local
 io : Symbol
 product : PaidGaussianProduct.Local
 sub : PaidFractionSubtraction.Local
 deriving Inhabited
noncomputable section
set_option synthInstance.maxSize 10000 in
deriving instance Fintype for Local
end
abbrev Config := TM2.Cfg (fun _ : Slot=>Bool) Label Local
abbrev inputSlot : Slot := .front PaidMatrixPrefixInput.rawSlot
abbrev outputSlot : Slot := .output
abbrev input := MatrixCodec.encode
abbrev output := SchmidtWedgeData.matrixOutput
def first (A : MatrixCodec.Matrix) (b : Bool) : G := if b then A 0 1 else A 0 0
def second (A : MatrixCodec.Matrix) (b : Bool) : G := if b then A 1 0 else A 1 1
def productValue (A : MatrixCodec.Matrix) (b : Bool) := SchmidtWedgeData.product (first A b) (second A b)
def component (z : G) (b : Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := if b then z.2 else z.1
def frontKey (b last imag : Bool) : Slot := .front (PaidMatrixPrefixInput.bankSlot last (if last then !b else b) imag)
def packCode (b : Bool) : Pack → Slot
 | .target => frontKey b false false | .sign => frontKey b false true
 | .precision => frontKey b true false | .coordinates => frontKey b true true
 | .output => .product b PaidGaussianProduct.inputSlot | k => .pack b k
def partKey (b imag : Bool) : Slot := .product b (if imag then PaidGaussianProduct.imagSlot else PaidGaussianProduct.realSlot)
def subCode (imag : Bool) (k : Sub) : Slot :=
 if k=PaidFractionSubtraction.sourceXSlot then partKey false imag
 else if k=PaidFractionSubtraction.sourceYSlot then partKey true imag else .sub imag k
def joinCode : Join → Slot
 | .first => .sub false PaidFractionSubtraction.outputSlot
 | .second => .sub true PaidFractionSubtraction.outputSlot
 | .input => .output | k => .join k

theorem packCode_inj (b : Bool) : Function.Injective (packCode b) := by
 cases b <;> intro a c h <;> cases a <;> cases c <;> simp_all [packCode,frontKey,PaidMatrixPrefixInput.bankSlot]
theorem packs_disjoint (a c : Pack) : packCode false a ≠ packCode true c := by
 cases a <;> cases c <;> simp [packCode,frontKey,PaidMatrixPrefixInput.bankSlot]
theorem subCode_inj (b : Bool) : Function.Injective (subCode b) := by
 intro a c h; simp only [subCode] at h; split_ifs at h <;> simp_all [partKey]
theorem joinCode_inj : Function.Injective joinCode := by
 intro a c h; cases a <;> cases c <;> simp_all [joinCode]
def getFront (v : Local) := v.front
def putFront (v : Local) (w : PaidMatrixPrefixInput.Local) : Local := {v with front:=w}
def getIO (v : Local) := v.io
def putIO (v : Local) (w : Symbol) : Local := {v with io:=w}
def getProduct (v : Local) := v.product
def putProduct (v : Local) (w : PaidGaussianProduct.Local) : Local := {v with product:=w}
def getSub (v : Local) := v.sub
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := {v with sub:=w}
def program : Label→TM2.Stmt (fun _ : Slot=>Bool) Label Local
 | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.pack false default) getFront putFront (PaidMatrixPrefixInput.program l)
 | .pack false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode false) (Label.pack false) (.pack true default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .pack true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (packCode true) (Label.pack true) (.product false default) getIO putIO (PaidIndexedScoreInputPack.program l)
 | .product false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.product false) (Label.product false) (.product true default) getProduct putProduct (PaidGaussianProduct.program l)
 | .product true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (Slot.product true) (Label.product true) (.sub false default) getProduct putProduct (PaidGaussianProduct.program l)
 | .sub false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (subCode false) (Label.sub false) (.sub true default) getSub putSub (PaidFractionSubtraction.program l)
 | .sub true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (subCode true) (Label.sub true) (.join default) getSub putSub (PaidFractionSubtraction.program l)
 | .join l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt joinCode Label.join .done getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _=>default) .halt
def initialStack (A : MatrixCodec.Matrix) : Slot→Bits := Function.update (fun _=>[]) inputSlot (input A).reverse
def initial (A : MatrixCodec.Matrix) : Config := TM2.init inputSlot (input A).reverse
noncomputable def afterFront (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.front (initialStack A) (PaidMatrixPrefixInput.finalState A [])
def packFinal (A : MatrixCodec.Matrix) (b : Bool) := PaidIndexedScoreInputPack.finalState
 (RedundantGridTable.encode (first A b).1) (RedundantGridTable.encode (second A b).1)
 (RedundantGridTable.encode (second A b).2) (RedundantGridTable.encode (first A b).2)
noncomputable def afterPack0 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (packCode false) (afterFront A) (packFinal A false)
noncomputable def afterPack1 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (packCode true) (afterPack0 A) (packFinal A true)
noncomputable def afterProduct0 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (Slot.product false) (afterPack1 A) (PaidGaussianProduct.finalState (first A false) (second A false))
noncomputable def afterProduct1 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (Slot.product true) (afterProduct0 A) (PaidGaussianProduct.finalState (first A true) (second A true))
noncomputable def afterSub0 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (subCode false) (afterProduct1 A)
 (PaidFractionSubtraction.finalState (productValue A false).1 (productValue A true).1)
noncomputable def afterSub1 (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (subCode true) (afterSub0 A)
 (PaidFractionSubtraction.finalState (productValue A false).2 (productValue A true).2)
noncomputable def finalState (A : MatrixCodec.Matrix) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame joinCode (afterSub1 A)
 (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (output A).reverse)
def packBudget (A : MatrixCodec.Matrix) (b : Bool) := PaidIndexedScoreInputPack.budget
 (RedundantGridTable.encode (first A b).1) (RedundantGridTable.encode (second A b).1)
 (RedundantGridTable.encode (second A b).2) (RedundantGridTable.encode (first A b).2)
def budget (A : MatrixCodec.Matrix) := PaidMatrixPrefixInput.budget A [] + packBudget A false + packBudget A true +
 PaidGaussianProduct.budget (first A false) (second A false) + PaidGaussianProduct.budget (first A true) (second A true) +
 PaidFractionSubtraction.budget (productValue A false).1 (productValue A true).1 +
 PaidFractionSubtraction.budget (productValue A false).2 (productValue A true).2 +
 PaidFractionMultiplicationAdditionHandoff.handoffBudget
 (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).1).reverse
 (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).2).reverse + 1
private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private def rank : Slot→ℕ
 | .front _ => 0 | .pack b _ => if b then 2 else 1
 | .product b k => if k=PaidGaussianProduct.inputSlot then (if b then 2 else 1) else (if b then 4 else 3)
 | .sub b _ => if b then 6 else 5 | _=>7
private def Fresh (p : ℕ) (S : Slot→Bits) := ∀j,p<rank j→S j=[]
private theorem fresh_mono {a b : ℕ} {S : Slot→Bits} (h : Fresh a S) (hab : a≤b) : Fresh b S :=
 fun j hj=>h j (lt_of_le_of_lt hab hj)
private theorem frame_fresh {K : Type} [DecidableEq K] (p : ℕ) (code : K→Slot)
 (S : Slot→Bits) (data : K→Bits) (hS : Fresh p S) (hc : ∀k, rank (code k) ≤ p) :
 Fresh p (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data) := by
 intro j hj
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by intro k hk; have h:=hc k; rw [hk] at h; omega)]
 exact hS j hj
private theorem front_fresh (A : MatrixCodec.Matrix) : Fresh 0 (afterFront A) := by
 apply frame_fresh
 · intro j hj; cases j <;> simp_all [rank,initialStack,inputSlot]
 · intro k; exact le_rfl
private theorem pack_rank (b : Bool) (k : Pack) : rank (packCode b k) ≤ if b then 2 else 1 := by
 cases b <;> cases k <;> simp [packCode,frontKey,rank]
private theorem pack0_fresh (A : MatrixCodec.Matrix) : Fresh 1 (afterPack0 A) :=
 frame_fresh 1 _ _ _ (fresh_mono (front_fresh A) (by decide)) (pack_rank false)
private theorem pack1_fresh (A : MatrixCodec.Matrix) : Fresh 2 (afterPack1 A) :=
 frame_fresh 2 _ _ _ (fresh_mono (pack0_fresh A) (by decide)) (pack_rank true)
private theorem product_rank (b : Bool) (k : Product) : rank (.product b k) ≤ if b then 4 else 3 := by
 cases b <;> simp [rank] <;> split_ifs <;> omega
private theorem product0_fresh (A : MatrixCodec.Matrix) : Fresh 3 (afterProduct0 A) :=
 frame_fresh 3 _ _ _ (fresh_mono (pack1_fresh A) (by decide)) (product_rank false)
private theorem product1_fresh (A : MatrixCodec.Matrix) : Fresh 4 (afterProduct1 A) :=
 frame_fresh 4 _ _ _ (fresh_mono (product0_fresh A) (by decide)) (product_rank true)
private theorem sub_rank (b : Bool) (k : Sub) : rank (subCode b k) ≤ if b then 6 else 5 := by
 simp only [subCode]; split_ifs <;> cases b <;> simp [partKey,rank]
 all_goals contradiction
private theorem sub0_fresh (A : MatrixCodec.Matrix) : Fresh 5 (afterSub0 A) :=
 frame_fresh 5 _ _ _ (fresh_mono (product1_fresh A) (by decide)) (sub_rank false)
private theorem sub1_fresh (A : MatrixCodec.Matrix) : Fresh 6 (afterSub1 A) :=
 frame_fresh 6 _ _ _ (fresh_mono (sub0_fresh A) (by decide)) (sub_rank true)
private theorem front_read (A : MatrixCodec.Matrix) (k : Front) :
 afterFront A (.front k)=PaidMatrixPrefixInput.finalState A [] k := by
 exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h=>Slot.front.inj h) k
private theorem pack0_outside (A : MatrixCodec.Matrix) (k : Pack) :
 afterPack0 A (packCode true k)=afterFront A (packCode true k) := by
 apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside
 intro a; exact packs_disjoint a k
private theorem pack_input0 (A : MatrixCodec.Matrix) (k : Pack) :
 afterFront A (packCode false k)=(PaidIndexedScoreInputPack.initial
 (RedundantGridTable.encode (first A false).1) (RedundantGridTable.encode (second A false).1)
 (RedundantGridTable.encode (second A false).2) (RedundantGridTable.encode (first A false).2)).stk k := by
 cases k <;> first
 | (rw [show packCode false _ = .front _ from rfl, front_read]; rfl)
 | (rw [front_fresh A _ (by decide)]; rfl)
private theorem pack_input1 (A : MatrixCodec.Matrix) (k : Pack) :
 afterPack0 A (packCode true k)=(PaidIndexedScoreInputPack.initial
 (RedundantGridTable.encode (first A true).1) (RedundantGridTable.encode (second A true).1)
 (RedundantGridTable.encode (second A true).2) (RedundantGridTable.encode (first A true).2)).stk k := by
 rw [pack0_outside]
 cases k <;> first
 | (rw [show packCode true _ = .front _ from rfl, front_read]; rfl)
 | (rw [front_fresh A _ (by decide)]; rfl)
private theorem packed_output (A : MatrixCodec.Matrix) (b : Bool) :
 packFinal A b .output=(SchmidtWedgeData.productInput (first A b) (second A b)).reverse := by
 simp [packFinal,PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot,
   PaidIndexedScoreInputPack.outputWord,SchmidtWedgeData.productInput,GaussianCodec.encode,List.append_assoc]
private theorem product_input0 (A : MatrixCodec.Matrix) (k : Product) :
 afterPack1 A (.product false k)=(PaidGaussianProduct.initial (first A false) (second A false)).stk k := by
 rw [PaidGaussianProduct.initial_state]
 by_cases hk:k=PaidGaussianProduct.inputSlot
 · subst k
   rw [afterPack1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (packCode true) _ _ _ (by
     intro j; cases j <;> simp [packCode,frontKey])]
   change afterPack0 A (packCode false .output)=_
   rw [afterPack0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (packCode_inj false),packed_output]
   simp [Function.update]
 · rw [pack1_fresh A _ (by simp [rank,hk])]
   simp [Function.update,hk]
private theorem product_input1 (A : MatrixCodec.Matrix) (k : Product) :
 afterProduct0 A (.product true k)=(PaidGaussianProduct.initial (first A true) (second A true)).stk k := by
 rw [afterProduct0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (Slot.product false) _ _ _ (by intro j; simp)]
 rw [PaidGaussianProduct.initial_state]
 by_cases hk:k=PaidGaussianProduct.inputSlot
 · subst k
   change afterPack1 A (packCode true .output)=_
   rw [afterPack1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (packCode_inj true),packed_output]
   simp [Function.update]
 · rw [pack1_fresh A _ (by simp [rank,hk])]
   simp [Function.update,hk]
private theorem product_output (A : MatrixCodec.Matrix) (b im : Bool) :
 afterProduct1 A (partKey b im)=(RedundantGridTable.encode (component (productValue A b) im)).reverse := by
 cases b
 · rw [afterProduct1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (Slot.product true) _ _ _ (by intro j; simp [partKey])]
   unfold afterProduct0 partKey
   rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h=>Slot.product.inj h |>.2)]
   cases im
   · exact PaidGaussianProduct.real_output _ _
   · exact PaidGaussianProduct.imag_output _ _
 · unfold afterProduct1 partKey
   rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h=>Slot.product.inj h |>.2)]
   cases im
   · exact PaidGaussianProduct.real_output _ _
   · exact PaidGaussianProduct.imag_output _ _
private theorem subs_disjoint (k : Sub) (b : Bool) : subCode false k ≠ partKey b true := by
 simp only [subCode]; split_ifs <;> cases b <;>
 simp [partKey,PaidGaussianProduct.realSlot,PaidGaussianProduct.imagSlot]
private theorem subtraction_initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (PaidFractionSubtraction.initial x y).stk=
 Function.update (Function.update (fun _=>[]) PaidFractionSubtraction.sourceXSlot (RedundantGridTable.encode x).reverse)
 PaidFractionSubtraction.sourceYSlot (RedundantGridTable.encode y).reverse := by
 funext k
 cases k with
 | negation k => cases k <;> rfl
 | addition k => rfl
 | source => rfl
 | restore => rfl
 | staging => rfl
 | first => rfl
 | temp b => rfl
private theorem sub_input0 (A : MatrixCodec.Matrix) (k : Sub) :
 afterProduct1 A (subCode false k)=(PaidFractionSubtraction.initial (productValue A false).1 (productValue A true).1).stk k := by
 rw [subtraction_initial]
 by_cases hx:k=PaidFractionSubtraction.sourceXSlot
 · subst k; rw [show subCode false PaidFractionSubtraction.sourceXSlot=partKey false false from rfl,product_output]; rfl
 by_cases hy:k=PaidFractionSubtraction.sourceYSlot
 · subst k; rw [show subCode false PaidFractionSubtraction.sourceYSlot=partKey true false from rfl,product_output]; rfl
 rw [show subCode false k=.sub false k from by simp [subCode,hx,hy],product1_fresh A _ (by simp [rank])]
 simp [Function.update,hx,hy]
private theorem sub_input1 (A : MatrixCodec.Matrix) (k : Sub) :
 afterSub0 A (subCode true k)=(PaidFractionSubtraction.initial (productValue A false).2 (productValue A true).2).stk k := by
 rw [subtraction_initial]
 by_cases hx:k=PaidFractionSubtraction.sourceXSlot
 · subst k
   rw [show subCode true PaidFractionSubtraction.sourceXSlot=partKey false true from rfl,
     afterSub0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (subCode false) _ _ _ (fun a=>subs_disjoint a false),product_output]; rfl
 by_cases hy:k=PaidFractionSubtraction.sourceYSlot
 · subst k
   rw [show subCode true PaidFractionSubtraction.sourceYSlot=partKey true true from rfl,
     afterSub0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (subCode false) _ _ _ (fun a=>subs_disjoint a true),product_output]; rfl
 rw [show subCode true k=.sub true k from by simp [subCode,hx,hy],sub0_fresh A _ (by simp [rank])]
 simp [Function.update,hx,hy]
private theorem sub_real_preserved (k : Sub) : subCode true k ≠ .sub false PaidFractionSubtraction.outputSlot := by
 simp only [subCode]; split_ifs <;> simp [partKey]
private theorem wedge_real (A : MatrixCodec.Matrix) :
 (SchmidtWedgeData.wedgeMatrix A).1 = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (productValue A false).1 (productValue A true).1 := by
 simp only [SchmidtWedgeData.wedgeMatrix,SchmidtWedgeData.subGaussian,
  SchmidtWedgeData.matrixProduct,productValue,first,second,
  if_neg (by decide : (1:Fin 2) ≠ 0),Bool.false_eq_true,if_false,if_true]
private theorem wedge_imag (A : MatrixCodec.Matrix) :
 (SchmidtWedgeData.wedgeMatrix A).2 = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (productValue A false).2 (productValue A true).2 := by
 simp only [SchmidtWedgeData.wedgeMatrix,SchmidtWedgeData.subGaussian,
  SchmidtWedgeData.matrixProduct,productValue,first,second,
  if_neg (by decide : (1:Fin 2) ≠ 0),Bool.false_eq_true,if_false,if_true]
private theorem join_input (A : MatrixCodec.Matrix) (k : Join) :
 afterSub1 A (joinCode k)=PaidFractionMultiplicationAdditionHandoff.state
 (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).1).reverse
 (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).2).reverse [] [] [] k := by
 cases k with
 | first =>
   have h : afterSub1 A (.sub false PaidFractionSubtraction.outputSlot)=
     (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).1).reverse := by
    rw [afterSub1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside (subCode true) _ _ _ sub_real_preserved]
    change afterSub0 A (subCode false PaidFractionSubtraction.outputSlot)=_
    rw [afterSub0,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (subCode_inj false),PaidFractionSubtraction.output]
    exact congrArg (fun x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac => (RedundantGridTable.encode x).reverse) (wedge_real A).symm
   simpa only [joinCode,PaidFractionMultiplicationAdditionHandoff.state] using h
 | second =>
   have h : afterSub1 A (subCode true PaidFractionSubtraction.outputSlot)=
     (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).2).reverse := by
    rw [afterSub1,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (subCode_inj true),PaidFractionSubtraction.output]
    exact congrArg (fun x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac => (RedundantGridTable.encode x).reverse) (wedge_imag A).symm
   simpa [joinCode,subCode,PaidFractionSubtraction.outputSlot,
    PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot,
    PaidFractionMultiplicationAdditionHandoff.state] using h
 | tempFirst => exact sub1_fresh A _ (by decide)
 | tempSecond => exact sub1_fresh A _ (by decide)
 | input => exact sub1_fresh A _ (by decide)
theorem initial_state (A : MatrixCodec.Matrix) : (initial A).stk=initialStack A := rfl

theorem source_exec (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A) ⟨none,default,finalState A⟩ (budget A) := by
 have e0:=lift Slot.front (fun _ _ h=>Slot.front.inj h) Label.front (.pack false default)
   getFront putFront (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidMatrixPrefixInput.program (fun _=>rfl)
   default (initialStack A) _ _ default default _ (PaidMatrixPrefixInput.source_exec A []) (by
     intro k; cases k <;>
       simp [initialStack,inputSlot,PaidMatrixPrefixInput.rawSlot,input,PaidMatrixPrefixInput.input])
 have e1:=lift (packCode false) (packCode_inj false) (Label.pack false) (.pack true default)
   getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
   default (afterFront A) _ _ default default _
   (PaidIndexedScoreInputPack.source_exec
     (RedundantGridTable.encode (first A false).1) (RedundantGridTable.encode (second A false).1)
     (RedundantGridTable.encode (second A false).2) (RedundantGridTable.encode (first A false).2)) (pack_input0 A)
 have e2:=lift (packCode true) (packCode_inj true) (Label.pack true) (.product false default)
   getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidIndexedScoreInputPack.program (fun _=>rfl)
   default (afterPack0 A) _ _ default default _
   (PaidIndexedScoreInputPack.source_exec
     (RedundantGridTable.encode (first A true).1) (RedundantGridTable.encode (second A true).1)
     (RedundantGridTable.encode (second A true).2) (RedundantGridTable.encode (first A true).2)) (pack_input1 A)
 have e3:=lift (Slot.product false) (fun _ _ h=>Slot.product.inj h |>.2) (Label.product false) (.product true default)
   getProduct putProduct (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianProduct.program (fun _=>rfl)
   default (afterPack1 A) _ _ default default _ (PaidGaussianProduct.source_exec (first A false) (second A false)) (product_input0 A)
 have e4:=lift (Slot.product true) (fun _ _ h=>Slot.product.inj h |>.2) (Label.product true) (.sub false default)
   getProduct putProduct (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidGaussianProduct.program (fun _=>rfl)
   default (afterProduct0 A) _ _ default default _ (PaidGaussianProduct.source_exec (first A true) (second A true)) (product_input1 A)
 have e5:=lift (subCode false) (subCode_inj false) (Label.sub false) (.sub true default)
   getSub putSub (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionSubtraction.program (fun _=>rfl)
   default (afterProduct1 A) _ _ default default _ (PaidFractionSubtraction.source_exec (productValue A false).1 (productValue A true).1) (sub_input0 A)
 have e6:=lift (subCode true) (subCode_inj true) (Label.sub true) (.join default)
   getSub putSub (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionSubtraction.program (fun _=>rfl)
   default (afterSub0 A) _ _ default default _ (PaidFractionSubtraction.source_exec (productValue A false).2 (productValue A true).2) (sub_input1 A)
 have ej:=PaidFractionMultiplicationAdditionHandoff.source_exec
   (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).1).reverse
   (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).2).reverse
 simp only [←List.reverse_append] at ej
 have e7:=lift joinCode joinCode_inj Label.join .done
   getIO putIO (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _=>rfl)
   default (afterSub1 A) _ _ default default _ ej (join_input A)
 have e8:Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState A⟩ ⟨none,default,finalState A⟩ 1:=⟨1,rfl,le_rfl⟩
 have hlabel : (default : Label) = .front default := rfl
 simpa only [initial,TM2.init,initialStack,afterFront,afterPack0,afterPack1,packFinal,
   afterProduct0,afterProduct1,afterSub0,afterSub1,finalState,budget,packBudget,
   putFront,putIO,putProduct,putSub,output,SchmidtWedgeData.matrixOutput,GaussianCodec.encode,hlabel] using
   (((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8

private theorem joined_output (S : Slot → Bits) (out : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame joinCode S (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] out) outputSlot = out := by
 have h:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at joinCode S
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] out) joinCode_inj .input
 simpa only [joinCode,outputSlot,PaidFractionMultiplicationAdditionHandoff.state] using h

theorem output_correct (A : MatrixCodec.Matrix) : finalState A outputSlot=(output A).reverse :=
 joined_output (afterSub1 A) (output A).reverse

def inputBudget (b : ℕ) := 50000*(64*b+97)^2+400*(32*b+49)^2+
 2*PaidGaussianProduct.inputBudget b+2*PaidFractionSubtraction.inputBudget (4*b+4) (4*b+4)+
 100*(64*b+93)^2+1
private theorem pair_bound {b : ℕ} {A : MatrixCodec.Matrix}
 (hA : RedundantPellSelection.MatrixBound b A) (w : Bool) :
 RedundantCayley.PairBound b (first A w) ∧ RedundantCayley.PairBound b (second A w) := by
 cases w <;> exact ⟨hA _ _,hA _ _⟩
private theorem value_bound {b : ℕ} {A : MatrixCodec.Matrix}
 (hA : RedundantPellSelection.MatrixBound b A) (w : Bool) : RedundantCayley.PairBound (4*b+4) (productValue A w) := by
 have h:=SchmidtWedgeData.product_bound (pair_bound hA w).1 (pair_bound hA w).2
 unfold productValue
 convert h using 1; omega
private theorem pack_bound {b : ℕ} {A : MatrixCodec.Matrix}
 (hA : RedundantPellSelection.MatrixBound b A) (w : Bool) : packBudget A w≤200*(32*b+49)^2 := by
 have h:=(pair_bound hA w)
 have h0:=RedundantGridTable.encode_length h.1.1
 have h1:=RedundantGridTable.encode_length h.1.2
 have h2:=RedundantGridTable.encode_length h.2.1
 have h3:=RedundantGridTable.encode_length h.2.2
 unfold packBudget PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
 apply Nat.mul_le_mul_left 200
 apply Nat.pow_le_pow_left _ 2
 omega

theorem budget_bound {b : ℕ} {A : MatrixCodec.Matrix} (hA : RedundantPellSelection.MatrixBound b A) :
 budget A ≤ inputBudget b := by
 have hf:PaidMatrixPrefixInput.budget A []≤50000*(64*b+97)^2 := by
   have hl:=MatrixCodec.encode_length hA
   unfold PaidMatrixPrefixInput.budget PaidMatrixPrefixInput.budgetCoefficient PaidMatrixPrefixInput.input
   simp only [List.append_nil]
   exact Nat.mul_le_mul_left 50000 (Nat.pow_le_pow_left (by omega) 2)
 have hp0:=pack_bound hA false
 have hp1:=pack_bound hA true
 have hm0:=PaidGaussianProduct.budget_bound (pair_bound hA false).1 (pair_bound hA false).2
 have hm1:=PaidGaussianProduct.budget_bound (pair_bound hA true).1 (pair_bound hA true).2
 have hv0:=value_bound hA false
 have hv1:=value_bound hA true
 have hs0:=PaidFractionSubtraction.budget_bound hv0.1 hv1.1
 have hs1:=PaidFractionSubtraction.budget_bound hv0.2 hv1.2
 have hw:=SchmidtWedgeData.wedgeMatrix_bound hA
 have h0:=RedundantGridTable.encode_length hw.1
 have h1:=RedundantGridTable.encode_length hw.2
 have hj:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=64*b+92)
   (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).1).reverse
   (RedundantGridTable.encode (SchmidtWedgeData.wedgeMatrix A).2).reverse
   (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
 rw [show 1+(64*b+92)=64*b+93 by omega] at hj
 unfold budget inputBudget
 omega

theorem inputBudget_cubic (b : ℕ) : inputBudget b≤100000000000000000000*(1+b)^3 := by
 have h:=PaidGaussianProduct.inputBudget_cubic b
 unfold inputBudget PaidFractionSubtraction.inputBudget
 nlinarith only [h,Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

theorem budget_cubic (A : MatrixCodec.Matrix) : budget A≤100000000000000000000*(1+(input A).length)^3 :=
 (budget_bound (MatrixCodec.encode_bound A)).trans (inputBudget_cubic _)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtWedge

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! The original Gaussian square, with three real multiplication executions.
The repeated mixed product is physically copied before the original addition.
The ledger retains every child residue for the parent's paid cleanup. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareSource
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev G := RedundantCayley.Gaussian
inductive Slot where
 | front (k : PaidGaussianInput.Slot) | sq (which : Bool) (k : PaidFractionSquare.Slot)
 | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot) | product (k : PaidFractionMultiplication.Slot) | sub (k : PaidFractionSubtraction.Slot)
 | copy (k : PaidWordCopy.Slot) | addition (k : PaidFractionAdditionFromCodecs.Slot) | join (k : PaidFractionMultiplicationAdditionHandoff.Slot) | output
 deriving DecidableEq, Fintype
inductive Label where
 | front (l : PaidGaussianInput.Label) | sq (which : Bool) (l : PaidFractionSquare.Label)
 | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | product (l : PaidFractionMultiplication.Label) | sub (l : PaidFractionSubtraction.Label)
 | copy (l : PaidWordCopy.Label) | addition (l : PaidFractionAdditionFromCodecs.Label) | join (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.front default⟩
structure Local where
 front : PaidGaussianInput.Local
 sqX : PaidFractionSquare.Local
 sqY : PaidFractionSquare.Local
 hand : PaidFractionMultiplicationAdditionHandoff.Local
 product : PaidFractionMultiplication.Local
 sub : PaidFractionSubtraction.Local
 copy : PaidWordCopy.Local
 addition : PaidFractionAdditionFromCodecs.Local
 join : PaidFractionMultiplicationAdditionHandoff.Local
 deriving Inhabited, Fintype
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev inputSlot : Slot := .front PaidGaussianInput.rawSlot
abbrev outputSlot : Slot := .output
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def component (z : G) (which : Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := if which then z.2 else z.1
def sourceKey (which : Bool) : Slot := .front (if which then PaidGaussianInput.imagSlot else PaidGaussianInput.realSlot)
def squareKey (which : Bool) : Slot := .sq which (.inl .output)
def sqCode (which : Bool) (k : PaidFractionSquare.Slot) : Slot :=
 if k = .inr 0 then sourceKey which else .sq which k
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => sourceKey false | .second => sourceKey true
 | .input => .product mulRaw | k => .hand k
def subCode (k : PaidFractionSubtraction.Slot) : Slot :=
 if k = PaidFractionSubtraction.sourceXSlot then squareKey false else if k = PaidFractionSubtraction.sourceYSlot then squareKey true else .sub k
def copyCode (k : PaidWordCopy.Slot) : Slot := if k = PaidWordCopy.sourceSlot then .product .output else .copy k
def addCode (k : PaidFractionAdditionFromCodecs.Slot) : Slot :=
 if k = .first then .product .output else if k = .second then .copy .output else .addition k
def joinCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .sub PaidFractionSubtraction.outputSlot | .second => .addition PaidFractionAdditionFromCodecs.outputSlot | .input => .output | k => .join k
theorem sqCode_inj (w : Bool) : Function.Injective (sqCode w) := by
 intro a b h; simp only [sqCode] at h; split_ifs at h <;> simp_all [sourceKey]
theorem handCode_inj : Function.Injective handCode := by
 intro a b h; cases a <;> cases b <;> simp_all [handCode, sourceKey]
theorem subCode_inj : Function.Injective subCode := by
 intro a b h; simp only [subCode] at h; split_ifs at h <;> simp_all [squareKey]
theorem copyCode_inj : Function.Injective copyCode := by
 intro a b h; simp only [copyCode] at h; split_ifs at h <;> simp_all
theorem addCode_inj : Function.Injective addCode := by
 intro a b h; simp only [addCode] at h; split_ifs at h <;> simp_all
theorem joinCode_inj : Function.Injective joinCode := by
 intro a b h; cases a <;> cases b <;> simp_all [joinCode]
def getFront (v : Local) := v.front
def putFront (v : Local) (w : PaidGaussianInput.Local) : Local := {v with front := w}
def getX (v : Local) := v.sqX
def putX (v : Local) (w : PaidFractionSquare.Local) : Local := {v with sqX := w}
def getY (v : Local) := v.sqY
def putY (v : Local) (w : PaidFractionSquare.Local) : Local := {v with sqY := w}
def getHand (v : Local) := v.hand
def putHand (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := {v with hand := w}
def getMul (v : Local) := v.product
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := {v with product := w}
def getSub (v : Local) := v.sub
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := {v with sub := w}
def getCopy (v : Local) := v.copy
def putCopy (v : Local) (w : PaidWordCopy.Local) : Local := {v with copy := w}
def getAdd (v : Local) := v.addition
def putAdd (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local := {v with addition := w}
def getJoin (v : Local) := v.join
def putJoin (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := {v with join := w}
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.sq false default) getFront putFront (PaidGaussianInput.program l)
 | .sq false l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (sqCode false) (Label.sq false) (.sq true default) getX putX (PaidFractionSquare.program l)
 | .sq true l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (sqCode true) (Label.sq true) (.hand default) getY putY (PaidFractionSquare.program l)
 | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand (.product default) getHand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
 | .product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.product Label.product (.sub default) getMul putMul (PaidFractionMultiplication.program l)
 | .sub l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt subCode Label.sub (.copy default) getSub putSub (PaidFractionSubtraction.program l)
 | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.addition default) getCopy putCopy (PaidWordCopy.program l)
 | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt addCode Label.addition (.join default) getAdd putAdd (PaidFractionAdditionFromCodecs.program l)
 | .join l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt joinCode Label.join .done getJoin putJoin (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _ => default) .halt
def xx (z : G) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.1
def yy (z : G) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 z.2
def xy (z : G) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 z.2
def realValue (z : G) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (xx z) (yy z)
def imagValue (z : G) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (xy z) (xy z)
def initialStack (z : G) : Slot → Bits := Function.update (fun _ => []) inputSlot (GaussianCodec.encode z).reverse
def initial (z : G) : Config := TM2.init inputSlot (GaussianCodec.encode z).reverse
theorem initial_state (z : G) : (initial z).stk = initialStack z := rfl
noncomputable def afterFront (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.front (initialStack z) (PaidGaussianInput.finalState z)
noncomputable def afterX (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (sqCode false) (afterFront z) (PaidFractionSquare.finalState z.1)
noncomputable def afterY (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (sqCode true) (afterX z) (PaidFractionSquare.finalState z.2)
def mulInput (z : G) := RedundantGridTable.encode z.1 ++ RedundantGridTable.encode z.2
noncomputable def afterHand (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode (afterY z) (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (mulInput z).reverse)
def mulFinal (z : G) := PaidFractionMultiplication.state (PaidFractionMultiplication.operands [] [] [] [] [] [] [] []) [] [] [] (RedundantGridTable.encode (xy z)).reverse
noncomputable def afterMul (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.product (afterHand z) (mulFinal z)
noncomputable def afterSub (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame subCode (afterMul z) (PaidFractionSubtraction.finalState (xx z) (yy z))
noncomputable def afterCopy (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame copyCode (afterSub z) (PaidWordCopy.finalState (RedundantGridTable.encode (xy z)))
noncomputable def afterAdd (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame addCode (afterCopy z) (PaidFractionAdditionFromCodecs.finalState (xy z) (xy z))
noncomputable def finalState (z : G) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame joinCode (afterAdd z)
 (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (GaussianCodec.encode (RedundantCayley.square z)).reverse)
def budget (z : G) : ℕ := PaidGaussianInput.budget z + PaidFractionSquare.budget z.1 + PaidFractionSquare.budget z.2 +
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse +
 5000000*(1+(mulInput z).length)^3 + PaidFractionSubtraction.budget (xx z) (yy z) +
 PaidWordCopy.budget (RedundantGridTable.encode (xy z)) + PaidFractionAdditionFromCodecs.budget (xy z) (xy z) +
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (realValue z)).reverse (RedundantGridTable.encode (imagValue z)).reverse + 1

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

private def rank : Slot → ℕ
 | .front _ => 0 | .sq false _ => 1 | .sq true _ => 2 | .hand _ => 3
 | .product _ => 4 | .sub _ => 5 | .copy _ => 6 | .addition _ => 7 | _ => 8
private def Fresh (p : ℕ) (S : Slot → Bits) := ∀ j, p < rank j → S j = []
private theorem fresh_mono {a b : ℕ} {S : Slot → Bits} (h : Fresh a S) (hab : a ≤ b) : Fresh b S :=
 fun j hj => h j (lt_of_le_of_lt hab hj)
private theorem frame_fresh {K : Type} [DecidableEq K] (p : ℕ) (code : K → Slot)
 (S : Slot → Bits) (data : K → Bits) (hS : Fresh p S) (hc : ∀ k, rank (code k) ≤ p) :
 Fresh p (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data) := by
 intro j hj
 rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by
   intro k hk; have h := hc k; rw [hk] at h; omega)]
 exact hS j hj
private theorem sq_rank (w : Bool) (k : PaidFractionSquare.Slot) :
 rank (sqCode w k) ≤ if w then 2 else 1 := by
 cases w <;> simp only [sqCode] <;> split_ifs <;> simp [rank,sourceKey]
private theorem front_fresh (z : G) : Fresh 0 (afterFront z) := by
 apply frame_fresh
 · intro j hj; cases j <;> simp_all [rank,initialStack,inputSlot]
 · intro k; exact le_rfl
private theorem x_fresh (z : G) : Fresh 1 (afterX z) :=
 frame_fresh 1 _ _ _ (fresh_mono (front_fresh z) (by decide)) (sq_rank false)
private theorem y_fresh (z : G) : Fresh 2 (afterY z) :=
 frame_fresh 2 _ _ _ (fresh_mono (x_fresh z) (by decide)) (sq_rank true)
private theorem hand_fresh (z : G) : Fresh 4 (afterHand z) := by
 apply frame_fresh 4 _ _ _ (fresh_mono (y_fresh z) (by decide))
 intro k; cases k <;> simp [handCode,sourceKey,rank]
private theorem mul_fresh (z : G) : Fresh 4 (afterMul z) :=
 frame_fresh 4 _ _ _ (hand_fresh z) (fun _ => le_rfl)
private theorem sub_fresh (z : G) : Fresh 5 (afterSub z) := by
 apply frame_fresh 5 _ _ _ (fresh_mono (mul_fresh z) (by decide))
 intro k; simp only [subCode]; split_ifs <;> simp [rank,squareKey]
private theorem copy_fresh (z : G) : Fresh 6 (afterCopy z) := by
 apply frame_fresh 6 _ _ _ (fresh_mono (sub_fresh z) (by decide))
 intro k; simp only [copyCode]; split_ifs <;> simp [rank]
private theorem add_fresh (z : G) : Fresh 7 (afterAdd z) := by
 apply frame_fresh 7 _ _ _ (fresh_mono (copy_fresh z) (by decide))
 intro k; simp only [addCode]; split_ifs <;> simp [rank]
private theorem x_at (z : G) (k : PaidFractionSquare.Slot) : afterX z (sqCode false k) = PaidFractionSquare.finalState z.1 k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (sqCode_inj false) k
private theorem y_at (z : G) (k : PaidFractionSquare.Slot) : afterY z (sqCode true k) = PaidFractionSquare.finalState z.2 k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (sqCode_inj true) k
private theorem y_other (z : G) (j : Slot) (h : ∀ k, sqCode true k ≠ j) :
 afterY z j = afterX z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
private theorem mul_other (z : G) (j : Slot) (h : ∀ k, Slot.product k ≠ j) :
 afterMul z j = afterHand z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
private theorem hand_other (z : G) (j : Slot) (h : ∀ k, handCode k ≠ j) :
 afterHand z j = afterY z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
private theorem sub_at (z : G) (k : PaidFractionSubtraction.Slot) : afterSub z (subCode k) = PaidFractionSubtraction.finalState (xx z) (yy z) k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ subCode_inj k
private theorem sub_other (z : G) (j : Slot) (h : ∀ k, subCode k ≠ j) :
 afterSub z j = afterMul z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
private theorem copy_at (z : G) (k : PaidWordCopy.Slot) : afterCopy z (copyCode k) = PaidWordCopy.finalState (RedundantGridTable.encode (xy z)) k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ copyCode_inj k
private theorem copy_other (z : G) (j : Slot) (h : ∀ k, copyCode k ≠ j) :
 afterCopy z j = afterSub z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
private theorem add_at (z : G) (k : PaidFractionAdditionFromCodecs.Slot) : afterAdd z (addCode k) = PaidFractionAdditionFromCodecs.finalState (xy z) (xy z) k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ addCode_inj k
private theorem add_other (z : G) (j : Slot) (h : ∀ k, addCode k ≠ j) :
 afterAdd z j = afterCopy z j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

private theorem square_initial (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (PaidFractionSquare.initial x).stk =
 Function.update (fun _ => []) (.inr 0) (RedundantGridTable.encode x).reverse := by
 funext k; cases k with
 | inl k => simp [PaidFractionSquare.initial,PaidFractionSquare.state,PaidFractionSquare.childInput]
 | inr i => fin_cases i <;> simp [PaidFractionSquare.initial,PaidFractionSquare.state]
private theorem x_input (z : G) (k : PaidFractionSquare.Slot) :
 afterFront z (sqCode false k) = (PaidFractionSquare.initial z.1).stk k := by
 rw [square_initial]
 by_cases hk : k = .inr 0
 · subst k
   change afterFront z (.front PaidGaussianInput.realSlot) = _
   rw [afterFront, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.front.inj h)]
   simpa using PaidGaussianInput.real_output z
 · rw [show sqCode false k = .sq false k by simp [sqCode,hk]]
   rw [front_fresh z _ (by simp [rank] : 0 < rank (.sq false k))]
   simp [hk]
private theorem y_input (z : G) (k : PaidFractionSquare.Slot) :
 afterX z (sqCode true k) = (PaidFractionSquare.initial z.2).stk k := by
 rw [square_initial]
 by_cases hk : k = .inr 0
 · subst k
   change afterX z (.front PaidGaussianInput.imagSlot) = _
   rw [afterX, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.front PaidGaussianInput.imagSlot) (by
     intro i; simp only [sqCode]; split_ifs <;> simp [sourceKey])]
   rw [afterFront, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.front.inj h)]
   simpa using PaidGaussianInput.imag_output z
 · rw [show sqCode true k = .sq true k by simp [sqCode,hk]]
   rw [x_fresh z _ (by simp [rank] : 1 < rank (.sq true k))]
   simp [hk]
private theorem x_source (z : G) : afterY z (sourceKey false) = (RedundantGridTable.encode z.1).reverse := by
 rw [y_other z _ (by intro k; simp only [sqCode]; split_ifs <;> simp [sourceKey])]
 change afterX z (sqCode false (.inr 0)) = _
 rw [x_at]; rfl
private theorem y_source (z : G) : afterY z (sourceKey true) = (RedundantGridTable.encode z.2).reverse := by
 change afterY z (sqCode true (.inr 0)) = _
 rw [y_at]; rfl
private theorem hand_input (z : G) (k : PaidFractionMultiplicationAdditionHandoff.Slot) :
 afterY z (handCode k) = PaidFractionMultiplicationAdditionHandoff.state (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse [] [] [] k := by
 cases k with
 | first => exact x_source z
 | second => exact y_source z
 | tempFirst => exact y_fresh z _ (by decide)
 | tempSecond => exact y_fresh z _ (by decide)
 | input => exact y_fresh z _ (by decide)
private theorem mul_input (z : G) (k : PaidFractionMultiplication.Slot) :
 afterHand z (.product k) = Function.update (fun _ => []) mulRaw (mulInput z).reverse k := by
 by_cases hk : k = mulRaw
 · subst k
   change afterHand z (handCode .input) = _
   rw [afterHand, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj]
   simp [PaidFractionMultiplicationAdditionHandoff.state]
 · rw [hand_other z _ (by intro i; cases i <;> simp [handCode,sourceKey,Ne.symm hk])]
   rw [y_fresh z _ (by simp [rank] : 2 < rank (.product k))]
   simp [hk]
private theorem square_x (z : G) : afterMul z (squareKey false) = (RedundantGridTable.encode (xx z)).reverse := by
 rw [mul_other z _ (by intro k; simp [squareKey]),
   hand_other z _ (by intro k; cases k <;> simp [handCode,sourceKey,squareKey]),
   y_other z _ (by intro k; simp only [sqCode]; split_ifs <;> simp [sourceKey,squareKey])]
 change afterX z (sqCode false (.inl .output)) = _
 rw [x_at]; rfl
private theorem square_y (z : G) : afterMul z (squareKey true) = (RedundantGridTable.encode (yy z)).reverse := by
 rw [mul_other z _ (by intro k; simp [squareKey]),
   hand_other z _ (by intro k; cases k <;> simp [handCode,sourceKey,squareKey])]
 change afterY z (sqCode true (.inl .output)) = _
 rw [y_at]; rfl
private theorem sub_initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (PaidFractionSubtraction.initial x y).stk =
 Function.update (Function.update (fun _ => []) PaidFractionSubtraction.sourceXSlot (RedundantGridTable.encode x).reverse)
 PaidFractionSubtraction.sourceYSlot (RedundantGridTable.encode y).reverse := by
 funext k
 cases k with
 | negation k => cases k <;> simp [PaidFractionSubtraction.initial,PaidFractionSubtraction.state,PaidFractionNegation.initial,
     PaidFractionNegation.state,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot]
 | _ => simp [PaidFractionSubtraction.initial,PaidFractionSubtraction.state,PaidFractionSubtraction.sourceXSlot,PaidFractionSubtraction.sourceYSlot]
private theorem sub_input (z : G) (k : PaidFractionSubtraction.Slot) :
 afterMul z (subCode k) = (PaidFractionSubtraction.initial (xx z) (yy z)).stk k := by
 rw [sub_initial]
 by_cases hx : k = PaidFractionSubtraction.sourceXSlot
 · subst k; simpa [subCode] using square_x z
 by_cases hy : k = PaidFractionSubtraction.sourceYSlot
 · subst k; simpa [subCode] using square_y z
 rw [show subCode k = .sub k by simp [subCode,hx,hy]]
 rw [mul_fresh z _ (by simp [rank] : 4 < rank (.sub k))]
 simp [hx,hy]
private theorem product_output (z : G) : afterSub z (.product .output) = (RedundantGridTable.encode (xy z)).reverse := by
 rw [sub_other z _ (by intro k; simp only [subCode]; split_ifs <;> simp [squareKey])]
 rw [afterMul, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.product.inj h)]
 rfl
private theorem copy_input (z : G) (k : PaidWordCopy.Slot) :
 afterSub z (copyCode k) = (PaidWordCopy.initial (RedundantGridTable.encode (xy z))).stk k := by
 by_cases hk : k = PaidWordCopy.sourceSlot
 · subst k; exact product_output z
 rw [show copyCode k = .copy k by simp [copyCode,hk]]
 rw [sub_fresh z _ (by simp [rank] : 5 < rank (.copy k))]
 cases k <;> simp_all [PaidWordCopy.initial,PaidWordCopy.state,PaidWordCopy.sourceSlot]
private theorem add_input (z : G) (k : PaidFractionAdditionFromCodecs.Slot) :
 afterCopy z (addCode k) = (PaidFractionAdditionFromCodecs.initial (xy z) (xy z)).stk k := by
 by_cases hx : k = .first
 · subst k; change afterCopy z (copyCode PaidWordCopy.sourceSlot) = _
   rw [copy_at]; rfl
 by_cases hy : k = .second
 · subst k; change afterCopy z (copyCode PaidWordCopy.outputSlot) = _
   rw [copy_at]; rfl
 rw [show addCode k = .addition k by simp [addCode,hx,hy]]
 rw [copy_fresh z _ (by simp [rank] : 6 < rank (.addition k))]
 cases k with
 | temp w => cases w <;> simp_all [PaidFractionAdditionFromCodecs.initial,PaidFractionAdditionFromCodecs.state]
 | _ => simp_all [PaidFractionAdditionFromCodecs.initial,PaidFractionAdditionFromCodecs.state]
private theorem join_input (z : G) (k : PaidFractionMultiplicationAdditionHandoff.Slot) :
 afterAdd z (joinCode k) = PaidFractionMultiplicationAdditionHandoff.state (RedundantGridTable.encode (realValue z)).reverse (RedundantGridTable.encode (imagValue z)).reverse [] [] [] k := by
 cases k with
 | first =>
   rw [show joinCode .first = .sub PaidFractionSubtraction.outputSlot by rfl,
     add_other z _ (by intro i; simp only [addCode]; split_ifs <;> simp),
     copy_other z _ (by intro i; simp only [copyCode]; split_ifs <;> simp)]
   have he : subCode PaidFractionSubtraction.outputSlot = .sub PaidFractionSubtraction.outputSlot := by decide
   rw [← he,sub_at,PaidFractionSubtraction.output]; rfl
 | second =>
   have he : addCode PaidFractionAdditionFromCodecs.outputSlot = .addition PaidFractionAdditionFromCodecs.outputSlot := by decide
   rw [show joinCode .second = .addition PaidFractionAdditionFromCodecs.outputSlot by rfl, ← he,add_at,PaidFractionAdditionFromCodecs.output]; rfl
 | tempFirst => exact add_fresh z _ (by decide)
 | tempSecond => exact add_fresh z _ (by decide)
 | input => exact add_fresh z _ (by decide)

theorem source_exec (z : G) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial z) ⟨none,default,finalState z⟩ (budget z) := by
 have e0 := lift Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.sq false default)
   getFront putFront (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidGaussianInput.program (fun _ => rfl)
   default (initialStack z) (PaidGaussianInput.initial z).stk (PaidGaussianInput.finalState z) default default _
   (PaidGaussianInput.source_exec z) (by
     intro k; rw [PaidGaussianInput.initial_state]; cases k <;> simp [initialStack,inputSlot,PaidGaussianInput.rawSlot])
 have e1 := lift (sqCode false) (sqCode_inj false) (Label.sq false) (.sq true default)
   getX putX (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionSquare.program (fun _ => rfl)
   default (afterFront z) (PaidFractionSquare.initial z.1).stk (PaidFractionSquare.finalState z.1) default default _
   (PaidFractionSquare.source_exec z.1) (x_input z)
 have e2 := lift (sqCode true) (sqCode_inj true) (Label.sq true) (.hand default)
   getY putY (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionSquare.program (fun _ => rfl)
   default (afterX z) (PaidFractionSquare.initial z.2).stk (PaidFractionSquare.finalState z.2) default default _
   (PaidFractionSquare.source_exec z.2) (y_input z)
 have eh := PaidFractionMultiplicationAdditionHandoff.source_exec (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse
 simp only [← List.reverse_append] at eh
 have e3 := lift handCode handCode_inj Label.hand (.product default)
   getHand putHand (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl)
   default (afterY z) _ _ default default _ eh (hand_input z)
 have em := PaidFractionMultiplication.source_exec z.1.num.1 z.1.num.2 z.1.den.1 z.1.den.2 z.2.num.1 z.2.num.2 z.2.den.1 z.2.den.2
 have hei : PaidFractionMultiplication.input z.1.num.1 z.1.num.2 z.1.den.1 z.1.den.2 z.2.num.1 z.2.num.2 z.2.den.1 z.2.den.2 = mulInput z := by
   simp [PaidFractionMultiplication.input,mulInput,RedundantGridTable.encode,RedundantGridTable.encode,List.append_assoc]
 have heo : PaidFractionMultiplication.output z.1.num.1 z.1.num.2 z.1.den.1 z.1.den.2 z.2.num.1 z.2.num.2 z.2.den.1 z.2.den.2 = RedundantGridTable.encode (xy z) :=
   PaidFractionMultiplication.output_encode_mul z.1 z.2
 rw [hei,heo] at em
 have e4 := lift Slot.product (fun _ _ h => Slot.product.inj h) Label.product (.sub default)
   getMul putMul (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplication.program (fun _ => rfl)
   default (afterHand z) _ _ default default _ em (mul_input z)
 have e5 := lift subCode subCode_inj Label.sub (.copy default)
   getSub putSub (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionSubtraction.program (fun _ => rfl)
   default (afterMul z) _ _ default default _ (PaidFractionSubtraction.source_exec (xx z) (yy z)) (sub_input z)
 have e6 := lift copyCode copyCode_inj Label.copy (.addition default)
   getCopy putCopy (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidWordCopy.program (fun _ => rfl)
   default (afterSub z) _ _ default default _ (PaidWordCopy.source_exec (RedundantGridTable.encode (xy z))) (copy_input z)
 have e7 := lift addCode addCode_inj Label.addition (.join default)
   getAdd putAdd (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionAdditionFromCodecs.program (fun _ => rfl)
   default (afterCopy z) _ _ default default _ (PaidFractionAdditionFromCodecs.source_exec (xy z) (xy z)) (add_input z)
 have ej := PaidFractionMultiplicationAdditionHandoff.source_exec (RedundantGridTable.encode (realValue z)).reverse (RedundantGridTable.encode (imagValue z)).reverse
 simp only [← List.reverse_append] at ej
 have e8 := lift joinCode joinCode_inj Label.join .done
   getJoin putJoin (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl)
   default (afterAdd z) _ _ default default _ ej (join_input z)
 have e9 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done,default,finalState z⟩ ⟨none,default,finalState z⟩ 1 :=
   ⟨1,rfl,le_rfl⟩
 have hlabel : (default : Label) = .front default := rfl
 simpa only [initial,TM2.init,initialStack,afterFront,afterX,afterY,afterHand,afterMul,afterSub,afterCopy,
   afterAdd,finalState,mulFinal,budget,putFront,putX,putY,putHand,putMul,putSub,putCopy,putAdd,putJoin,
   GaussianCodec.encode,RedundantCayley.square,realValue,imagValue,xx,yy,xy,hlabel] using
   ((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9

theorem output (z : G) : finalState z outputSlot =
 (GaussianCodec.encode (RedundantCayley.square z)).reverse := by
 change finalState z (joinCode .input) = _
 rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ joinCode_inj]; rfl

def inputBudget (b : ℕ) : ℕ :=
 10000*(16*b+25)^2 + 2*(5100000*(16*b+25)^3) + 100*(8*b+13)^2 +
 5000000*(16*b+25)^3 + PaidFractionSubtraction.inputBudget (2*b+1) (2*b+1) +
 100*(16*b+21)^2 + PaidFractionAdditionFromCodecs.inputBudget (2*b+1) (2*b+1) + 100*(32*b+45)^2 + 1

theorem budget_bound {b : ℕ} {z : G} (hz : RedundantCayley.PairBound b z) :
 budget z ≤ inputBudget b := by
 have hx := hz.1
 have hy := hz.2
 have hxx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*b+1) (xx z) := by simpa only [xx,two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx hx
 have hyy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*b+1) (yy z) := by simpa only [yy,two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy hy
 have hxy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2*b+1) (xy z) := by simpa only [xy,two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx hy
 have hr : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*b+4) (realValue z) := by
   have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound hxx hyy
   unfold realValue
   convert h using 1; omega
 have hi : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (4*b+4) (imagValue z) := by
   have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound hxy hxy
   unfold imagValue
   convert h using 1; omega
 have hfront : PaidGaussianInput.budget z ≤ 10000*(16*b+25)^2 := by
   unfold PaidGaussianInput.budget PaidGaussianInput.budgetCoefficient PaidGaussianInput.input
   apply Nat.mul_le_mul_left
   apply Nat.pow_le_pow_left
   have h := GaussianCodec.encode_length hz
   omega
 have hqx := PaidFractionSquare.budget_bound hx
 have hqy := PaidFractionSquare.budget_bound hy
 have hxlen := RedundantGridTable.encode_length hx
 have hylen := RedundantGridTable.encode_length hy
 have hxyl := RedundantGridTable.encode_length hxy
 have hrl := RedundantGridTable.encode_length hr
 have hil := RedundantGridTable.encode_length hi
 have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L := 8*b+12) (RedundantGridTable.encode z.1).reverse (RedundantGridTable.encode z.2).reverse
   (by simpa only [List.length_reverse] using hxlen)
   (by simpa only [List.length_reverse] using hylen)
 rw [show 1+(8*b+12)=8*b+13 by omega] at hh
 have hm : 5000000*(1+(mulInput z).length)^3 ≤ 5000000*(16*b+25)^3 := by
   apply Nat.mul_le_mul_left
   apply Nat.pow_le_pow_left
   simp only [mulInput,List.length_append]
   omega
 have hs := PaidFractionSubtraction.budget_bound hxx hyy
 have hw : PaidWordCopy.budget (RedundantGridTable.encode (xy z)) ≤ 100*(16*b+21)^2 := by
   apply (PaidWordCopy.budget_bound _).trans
   apply Nat.mul_le_mul_left
   apply Nat.pow_le_pow_left
   omega
 have ha := PaidFractionAdditionFromCodecs.budget_bound hxy hxy
 have hj := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L := 32*b+44)
   (RedundantGridTable.encode (realValue z)).reverse (RedundantGridTable.encode (imagValue z)).reverse
   (by simp only [List.length_reverse]; omega)
   (by simp only [List.length_reverse]; omega)
 rw [show 1+(32*b+44)=32*b+45 by omega] at hj
 unfold budget inputBudget
 omega

theorem inputBudget_cubic (b : ℕ) :
 inputBudget b ≤ 10000000000000000*(1+b)^3 := by
 unfold inputBudget PaidFractionSubtraction.inputBudget PaidFractionAdditionFromCodecs.inputBudget
 nlinarith only [Nat.zero_le b, Nat.zero_le (b^2), Nat.zero_le (b^3)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareSource

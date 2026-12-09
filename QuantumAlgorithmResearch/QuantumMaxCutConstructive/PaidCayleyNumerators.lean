import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual shared-input production of the three original Cayley fractions.
The square's preserved input feeds the final multiplication. Subtraction
preserves its actual one/square source banks, which the adder then consumes.
Arithmetic residue is retained explicitly for the parent's paid cleanup.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyNumerators
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

inductive Slot where
  | square (k : PaidFractionSquare.Slot) | one | two
  | sub (k : PaidFractionSubtraction.Slot) | addition (k : PaidFractionAdditionFromCodecs.Slot)
  | handoff (k : PaidFractionMultiplicationAdditionHandoff.Slot) | multiply (k : PaidFractionMultiplication.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | square (l : PaidFractionSquare.Label) | seed | sub (l : PaidFractionSubtraction.Label)
  | addition (l : PaidFractionAdditionFromCodecs.Label)
  | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | multiply (l : PaidFractionMultiplication.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.square default⟩
abbrev Local := PaidFractionSquare.Local × PaidFractionSubtraction.Local ×
  PaidFractionAdditionFromCodecs.Local × PaidFractionMultiplicationAdditionHandoff.Local × PaidFractionMultiplication.Local
instance : Inhabited Local := ⟨(default, default, default, default, default)⟩
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev inputSlot : Slot := .square (.inr 0)
abbrev squareOutput : Slot := .square (.inl .output)
abbrev denSlot : Slot := .addition PaidFractionAdditionFromCodecs.outputSlot
abbrev realNumSlot : Slot := .sub PaidFractionSubtraction.outputSlot
abbrev imagNumSlot : Slot := .multiply .output
abbrev mulRaw : PaidFractionMultiplication.Slot := .work (.work .raw)
def squareValue (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul t t
def den (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)
def realNum (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)
def imagNum (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) t
def subCode (k : PaidFractionSubtraction.Slot) : Slot :=
  if k = PaidFractionSubtraction.sourceXSlot then .one
  else if k = PaidFractionSubtraction.sourceYSlot then squareOutput else .sub k
def addCode (k : PaidFractionAdditionFromCodecs.Slot) : Slot :=
  if k = .first then .one else if k = .second then squareOutput else .addition k
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .two | .second => inputSlot | .input => .multiply mulRaw | k => .handoff k
theorem subCode_inj : Function.Injective subCode := by
  intro a b h; simp only [subCode] at h; split_ifs at h <;> simp_all
theorem addCode_inj : Function.Injective addCode := by
  intro a b h; simp only [addCode] at h; split_ifs at h <;> simp_all
theorem handCode_inj : Function.Injective handCode := by
  intro a b h; cases a <;> cases b <;> simp_all [handCode]

def getSquare (v : Local) := v.1
def putSquare (v : Local) (w : PaidFractionSquare.Local) : Local := (w, v.2)
def getSub (v : Local) := v.2.1
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := (v.1, w, v.2.2)
def getAdd (v : Local) := v.2.2.1
def putAdd (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local := (v.1, v.2.1, w, v.2.2.2)
def getHand (v : Local) := v.2.2.2.1
def putHand (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := (v.1, v.2.1, v.2.2.1, w, v.2.2.2.2)
def getMul (v : Local) := v.2.2.2.2
def putMul (v : Local) (w : PaidFractionMultiplication.Local) : Local := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .square l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.square Label.square .seed getSquare putSquare (PaidFractionSquare.program l)
  | .seed => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .one (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits .two (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)) (.goto (fun _ => .sub default)))
  | .sub l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt subCode Label.sub (.addition default) getSub putSub (PaidFractionSubtraction.program l)
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt addCode Label.addition (.handoff default) getAdd putAdd (PaidFractionAdditionFromCodecs.program l)
  | .handoff l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.handoff (.multiply default) getHand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
  | .multiply l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.multiply Label.multiply .done getMul putMul (PaidFractionMultiplication.program l)
  | .done => .load (fun _ => default) .halt

def initialStack (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Function.update (fun _ => []) inputSlot (RedundantGridTable.encode t).reverse
def initial (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config := TM2.init inputSlot (RedundantGridTable.encode t).reverse
theorem initial_state (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (initial t).stk =
    Function.update (fun _ => []) inputSlot (RedundantGridTable.encode t).reverse := rfl
noncomputable def afterSquare (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.square (initialStack t) (PaidFractionSquare.finalState t)
noncomputable def afterSeed (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Function.update
  (Function.update (afterSquare t) .one (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).reverse)
  .two (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse
noncomputable def afterSub (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame subCode (afterSeed t) (PaidFractionSubtraction.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t))
noncomputable def afterAdd (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame addCode (afterSub t) (PaidFractionAdditionFromCodecs.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t))
def mulInput (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) ++ RedundantGridTable.encode t
def mulFinal (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidFractionMultiplication.Slot → Bits :=
  PaidFractionMultiplication.state (PaidFractionMultiplication.operands [] [] [] [] [] [] [] []) [] [] []
    (RedundantGridTable.encode (imagNum t)).reverse
noncomputable def afterHand (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode (afterAdd t)
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (mulInput t).reverse)
noncomputable def finalState (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.multiply (afterHand t) (mulFinal t)
def budget (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ := PaidFractionSquare.budget t + 201 +
  PaidFractionSubtraction.budget (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t) +
  PaidFractionAdditionFromCodecs.budget (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t) +
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse (RedundantGridTable.encode t).reverse +
  5000000 * (1 + (mulInput t).length) ^ 3 + 1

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

theorem square_at (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionSquare.Slot) : afterSquare t (.square k) = PaidFractionSquare.finalState t k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.square.inj h) k
private theorem square_other (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : Slot) (h : ∀ k, Slot.square k ≠ j) : afterSquare t j = initialStack t j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem sub_at (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionSubtraction.Slot) : afterSub t (subCode k) = PaidFractionSubtraction.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ subCode_inj k
private theorem sub_other (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : Slot) (h : ∀ k, subCode k ≠ j) : afterSub t j = afterSeed t j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem add_at (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionAdditionFromCodecs.Slot) : afterAdd t (addCode k) = PaidFractionAdditionFromCodecs.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ addCode_inj k
private theorem add_other (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : Slot) (h : ∀ k, addCode k ≠ j) : afterAdd t j = afterSub t j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem hand_at (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionMultiplicationAdditionHandoff.Slot) :
    afterHand t (handCode k) = PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (mulInput t).reverse k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj k
private theorem hand_other (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : Slot) (h : ∀ k, handCode k ≠ j) : afterHand t j = afterAdd t j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

private theorem sub_initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (PaidFractionSubtraction.initial x y).stk =
    Function.update (Function.update (fun _ => []) PaidFractionSubtraction.sourceXSlot (RedundantGridTable.encode x).reverse)
      PaidFractionSubtraction.sourceYSlot (RedundantGridTable.encode y).reverse := by
  funext k
  cases k with
  | negation k => cases k <;> simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionNegation.initial,
      PaidFractionNegation.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | _ => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]

private theorem sub_input (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionSubtraction.Slot) :
    afterSeed t (subCode k) = (PaidFractionSubtraction.initial (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)).stk k := by
  rw [sub_initial]
  by_cases hx : k = PaidFractionSubtraction.sourceXSlot
  · subst k; simp [subCode, afterSeed]
  by_cases hy : k = PaidFractionSubtraction.sourceYSlot
  · subst k
    simp [subCode, afterSeed, square_at, PaidFractionSquare.finalState, PaidFractionSquare.state, squareValue]
  rw [show subCode k = .sub k by simp [subCode, hx, hy]]
  simp only [afterSeed, Function.update_of_ne (by simp : Slot.sub k ≠ .two), Function.update_of_ne (by simp : Slot.sub k ≠ .one)]
  rw [square_other t (.sub k) (by intro i; simp)]
  simp [initialStack, hx, hy]

private theorem add_input (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionAdditionFromCodecs.Slot) :
    afterSub t (addCode k) = (PaidFractionAdditionFromCodecs.initial (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)).stk k := by
  by_cases hx : k = .first
  · subst k
    have he : subCode PaidFractionSubtraction.sourceXSlot = .one := rfl
    rw [show addCode .first = .one by rfl, ← he, sub_at, PaidFractionSubtraction.sourceX]
    rfl
  by_cases hy : k = .second
  · subst k
    have he : subCode PaidFractionSubtraction.sourceYSlot = squareOutput := by decide
    rw [show addCode .second = squareOutput by rfl, ← he, sub_at, PaidFractionSubtraction.sourceY]
    rfl
  rw [show addCode k = .addition k by simp [addCode, hx, hy],
    sub_other t (.addition k) (by intro i; simp only [subCode]; split_ifs <;> simp)]
  simp only [afterSeed, Function.update_of_ne (by simp : Slot.addition k ≠ .two), Function.update_of_ne (by simp : Slot.addition k ≠ .one)]
  rw [square_other t (.addition k) (by intro i; simp)]
  cases k with
  | temp bank => cases bank <;> simp_all [PaidFractionAdditionFromCodecs.initial, PaidFractionAdditionFromCodecs.state, initialStack]
  | _ => simp_all [PaidFractionAdditionFromCodecs.initial, PaidFractionAdditionFromCodecs.state, initialStack]

private theorem hand_input (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionMultiplicationAdditionHandoff.Slot) :
    afterAdd t (handCode k) = PaidFractionMultiplicationAdditionHandoff.state
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse (RedundantGridTable.encode t).reverse [] [] [] k := by
  cases k with
  | first =>
    rw [show handCode .first = .two by rfl,
      add_other t .two (by intro i; simp only [addCode]; split_ifs <;> simp),
      sub_other t .two (by intro i; simp only [subCode]; split_ifs <;> simp)]
    simp [afterSeed, PaidFractionMultiplicationAdditionHandoff.state]
  | second =>
    rw [show handCode .second = inputSlot by rfl,
      add_other t inputSlot (by intro i; simp only [addCode]; split_ifs <;> simp),
      sub_other t inputSlot (by intro i; simp only [subCode]; split_ifs <;> simp)]
    simp [afterSeed, square_at, PaidFractionSquare.finalState, PaidFractionSquare.state,
      PaidFractionMultiplicationAdditionHandoff.state]
  | tempFirst =>
    rw [show handCode .tempFirst = .handoff .tempFirst by rfl,
      add_other t (.handoff .tempFirst) (by intro i; simp only [addCode]; split_ifs <;> simp),
      sub_other t (.handoff .tempFirst) (by intro i; simp only [subCode]; split_ifs <;> simp)]
    simp only [afterSeed, Function.update_of_ne (by simp : Slot.handoff .tempFirst ≠ .two), Function.update_of_ne (by simp : Slot.handoff .tempFirst ≠ .one)]
    rw [square_other t (.handoff .tempFirst) (by intro i; simp)]
    rfl
  | tempSecond =>
    rw [show handCode .tempSecond = .handoff .tempSecond by rfl,
      add_other t (.handoff .tempSecond) (by intro i; simp only [addCode]; split_ifs <;> simp),
      sub_other t (.handoff .tempSecond) (by intro i; simp only [subCode]; split_ifs <;> simp)]
    simp only [afterSeed, Function.update_of_ne (by simp : Slot.handoff .tempSecond ≠ .two), Function.update_of_ne (by simp : Slot.handoff .tempSecond ≠ .one)]
    rw [square_other t (.handoff .tempSecond) (by intro i; simp)]
    rfl
  | input =>
    rw [show handCode .input = .multiply mulRaw by rfl,
      add_other t (.multiply mulRaw) (by intro i; simp only [addCode]; split_ifs <;> simp),
      sub_other t (.multiply mulRaw) (by intro i; simp only [subCode]; split_ifs <;> simp)]
    simp only [afterSeed, Function.update_of_ne (by simp : Slot.multiply mulRaw ≠ .two), Function.update_of_ne (by simp : Slot.multiply mulRaw ≠ .one)]
    rw [square_other t (.multiply mulRaw) (by intro i; simp)]
    rfl

private theorem mul_input (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidFractionMultiplication.Slot) :
    afterHand t (.multiply k) = Function.update (fun _ => []) mulRaw (mulInput t).reverse k := by
  by_cases hk : k = mulRaw
  · subst k
    have he : handCode .input = .multiply mulRaw := rfl
    rw [← he, hand_at]
    simp [PaidFractionMultiplicationAdditionHandoff.state]
  rw [hand_other t (.multiply k) (by intro i; cases i <;> simp [handCode, Ne.symm hk]),
    add_other t (.multiply k) (by intro i; simp only [addCode]; split_ifs <;> simp),
    sub_other t (.multiply k) (by intro i; simp only [subCode]; split_ifs <;> simp)]
  simp only [afterSeed, Function.update_of_ne (by simp : Slot.multiply k ≠ .two), Function.update_of_ne (by simp : Slot.multiply k ≠ .one)]
  rw [square_other t (.multiply k) (by intro i; simp)]
  simp [initialStack, hk]

theorem source_exec (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init inputSlot (RedundantGridTable.encode t).reverse)
      ⟨none, default, finalState t⟩ (budget t) := by
  have e0 := lift Slot.square (fun _ _ h => Slot.square.inj h) Label.square .seed getSquare putSquare
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionSquare.program (fun _ => rfl)
    default (initialStack t) (PaidFractionSquare.initial t).stk (PaidFractionSquare.finalState t)
    default default _ (PaidFractionSquare.source_exec t) (by
      intro k
      cases k with
      | inl k => simp [PaidFractionSquare.initial, PaidFractionSquare.state, PaidFractionSquare.childInput, initialStack]
      | inr i => fin_cases i <;> simp [PaidFractionSquare.initial, PaidFractionSquare.state, initialStack])
  have e1 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .seed, default, afterSquare t⟩
      ⟨some (.sub default), default, afterSeed t⟩ 201 := by
    have hone : afterSquare t .one = [] := by rw [square_other t .one (by intro i; simp)]; rfl
    have htwo : afterSquare t .two = [] := by rw [square_other t .two (by intro i; simp)]; rfl
    refine ⟨1, ?_, ?_⟩
    · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one, TM2.step, program, TM2.stepAux, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step, afterSeed]
      simp [hone, htwo]
    · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock, program, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,
        hone, htwo, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat, natBits]
      decide
  have e2 := lift subCode subCode_inj Label.sub (.addition default) getSub putSub
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionSubtraction.program (fun _ => rfl)
    default (afterSeed t) (PaidFractionSubtraction.initial (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)).stk
    (PaidFractionSubtraction.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)) default default _
    (PaidFractionSubtraction.source_exec (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)) (sub_input t)
  have e3 := lift addCode addCode_inj Label.addition (.handoff default) getAdd putAdd
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionAdditionFromCodecs.program (fun _ => rfl)
    default (afterSub t) (PaidFractionAdditionFromCodecs.initial (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)).stk
    (PaidFractionAdditionFromCodecs.finalState (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)) default default _
    (PaidFractionAdditionFromCodecs.source_exec (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (squareValue t)) (add_input t)
  have eh := PaidFractionMultiplicationAdditionHandoff.source_exec
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse (RedundantGridTable.encode t).reverse
  simp only [← List.reverse_append] at eh
  have e4 := lift handCode handCode_inj Label.handoff (.multiply default) getHand putHand
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl)
    default (afterAdd t) _ _ default default _ eh (hand_input t)
  have em := PaidFractionMultiplication.source_exec 2 0 1 0 t.num.1 t.num.2 t.den.1 t.den.2
  have hei : PaidFractionMultiplication.input 2 0 1 0 t.num.1 t.num.2 t.den.1 t.den.2 = mulInput t := by
    simp [mulInput, PaidFractionMultiplication.input, RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat, List.append_assoc]
  have heo : PaidFractionMultiplication.output 2 0 1 0 t.num.1 t.num.2 t.den.1 t.den.2 = RedundantGridTable.encode (imagNum t) :=
    PaidFractionMultiplication.output_encode_mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) t
  rw [hei, heo] at em
  have e5 := lift Slot.multiply (fun _ _ h => Slot.multiply.inj h) Label.multiply .done getMul putMul
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplication.program (fun _ => rfl)
    default (afterHand t) _ _ default default _ em (mul_input t)
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState t⟩ ⟨none, default, finalState t⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .square default := rfl
  simpa only [TM2.init, initialStack, afterSquare, afterSeed, afterSub, afterAdd, afterHand, finalState, mulFinal,
    budget, putSquare, putSub, putAdd, putHand, putMul, mulInput, hlabel] using (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6

theorem imagNum_output (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState t imagNumSlot = (RedundantGridTable.encode (imagNum t)).reverse := by
  rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.multiply.inj h) PaidFractionMultiplication.Slot.output]
  rfl
theorem den_output (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState t denSlot = (RedundantGridTable.encode (den t)).reverse := by
  rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ denSlot (by intro k; simp),
    hand_other t denSlot (by intro k; cases k <;> simp [handCode])]
  have he : addCode PaidFractionAdditionFromCodecs.outputSlot = denSlot := by decide
  rw [← he, add_at, PaidFractionAdditionFromCodecs.output]
  rfl
theorem realNum_output (t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : finalState t realNumSlot = (RedundantGridTable.encode (realNum t)).reverse := by
  rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ realNumSlot (by intro k; simp),
    hand_other t realNumSlot (by intro k; cases k <;> simp [handCode]),
    add_other t realNumSlot (by intro k; simp only [addCode]; split_ifs <;> simp)]
  have he : subCode PaidFractionSubtraction.outputSlot = realNumSlot := by decide
  rw [← he, sub_at, PaidFractionSubtraction.output]
  rfl

def sizeBudget (b : ℕ) : ℕ := 5100000 * (16 * b + 25) ^ 3 + 202 +
  PaidFractionSubtraction.inputBudget 0 (2 * b + 1) + PaidFractionAdditionFromCodecs.inputBudget 0 (2 * b + 1) +
  100 * (8 * b + 13) ^ 2 + 5000000 * (8 * b + 23) ^ 3
theorem budget_bound {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) : budget t ≤ sizeBudget b := by
  have h1 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound 0 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide)
  have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * b + 1) (squareValue t) := by simpa only [two_mul, squareValue] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ht ht
  have hsq := PaidFractionSquare.budget_bound ht
  have hsub := PaidFractionSubtraction.budget_bound h1 hs
  have hadd := PaidFractionAdditionFromCodecs.budget_bound h1 hs
  have hlen := RedundantGridTable.encode_length ht
  have htwo : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse.length = 10 := rfl
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L := 8 * b + 12)
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).reverse (RedundantGridTable.encode t).reverse
    (by rw [htwo]; omega) (by simpa only [List.length_reverse] using hlen)
  rw [show 1 + (8 * b + 12) = 8 * b + 13 by omega] at hh
  have hm : 5000000 * (1 + (mulInput t).length) ^ 3 ≤ 5000000 * (8 * b + 23) ^ 3 := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [mulInput, List.length_append]
    have htwo : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length = 10 := rfl
    omega
  unfold budget sizeBudget
  omega
theorem den_bound {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * b + 3) (den t) := by
  have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ht ht
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (b := 0) (n := 1) (by decide)) hs
  unfold den squareValue
  convert h using 1; omega
theorem realNum_bound {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (2 * b + 3) (realNum t) := by
  have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound ht ht
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (b := 0) (n := 1) (by decide)) hs
  unfold realNum squareValue
  convert h using 1; omega
theorem imagNum_bound {b : ℕ} {t : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (ht : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b t) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (b + 2) (imagNum t) := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (b := 1) (n := 2) (by decide)) ht
  unfold imagNum
  convert h using 1; omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyNumerators

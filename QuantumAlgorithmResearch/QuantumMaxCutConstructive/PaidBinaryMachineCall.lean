import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Invoke a real raw machine on two physically produced words.
The existing four-transfer handoff consumes the two reversed input stacks.
Its actual concatenation is the called machine's input; no concatenated tape
or machine execution is manufactured by the parent program.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
abbrev H := PaidFractionMultiplicationAdditionHandoff.Slot
inductive Slot where
  | handoff (k : H) | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  deriving DecidableEq, Fintype
inductive Label (q : ℕ) where
  | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q) | done
  deriving DecidableEq, Fintype
instance (q : ℕ) : Inhabited (Label q) := ⟨.handoff default⟩
abbrev Local := Symbol × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (q : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q) Local
abbrev leftSlot : Slot := .handoff .first
abbrev rightSlot : Slot := .handoff .second
abbrev outputSlot : Slot := .call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
def handoffCode : H → Slot
  | .input => .call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot
  | k => .handoff k
theorem handoffCode_inj : Function.Injective handoffCode := by
  intro a b h; cases a <;> cases b <;> simp_all [handoffCode]
def getH (v : Local) := v.1
def putH (v : Local) (w : Symbol) : Local := (w, v.2)
def getCall (v : Local) := v.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, w)
def program {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1))) :
    Label q → TM2.Stmt (fun _ : Slot => Bool) (Label q) Local
  | .handoff l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff (.call default)
      getH putH (PaidFractionMultiplicationAdditionHandoff.program l)
  | .call l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.call Label.call .done
      getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
  | .done => .load (fun _ => default) .halt
def state (left right raw output : Bits) : Slot → Bits
  | .handoff .first => left
  | .handoff .second => right
  | .call .raw => raw
  | .call .output => output
  | _ => []
def initial {q : ℕ} (left right : Bits) : Config q :=
  ⟨some default, default, state left.reverse right.reverse [] []⟩
def finalState (output : Bits) : Slot → Bits := state [] [] [] output.reverse
def budget (left right : Bits) (time : ℕ) : ℕ :=
  PaidFractionMultiplicationAdditionHandoff.handoffBudget left.reverse right.reverse +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (left.length + right.length) time + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    {K Λ σ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label q) (ret : Label q) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program M (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P (program M) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    (left right output : Bits) (time space : ℕ)
    (h : Runs M (left ++ right) output time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial left right)
      ⟨none, default, finalState output⟩ (budget left right time) := by
  have e0 := lift M handoffCode handoffCode_inj Label.handoff (.call default)
    getH putH (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default
    (state left.reverse right.reverse [] []) (state [] [] (left ++ right).reverse [])
    (PaidFractionMultiplicationAdditionHandoff.state left.reverse right.reverse [] [] [])
    (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (right.reverse ++ left.reverse))
    default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec left.reverse right.reverse)
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> simp [handoffCode, state,
        PaidFractionMultiplicationAdditionHandoff.state, List.reverse_append])
    (by
      intro j hj
      cases j with
      | handoff k => cases k <;> first | rfl | exact (hj .first rfl).elim | exact (hj .second rfl).elim
      | call k => cases k <;> first | rfl | exact (hj .input rfl).elim)
  have e1 := lift M Slot.call (fun _ _ h => Slot.call.inj h) Label.call .done
    getCall putCall (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _ => rfl) default
    (state [] [] (left ++ right).reverse []) (finalState output)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) (left ++ right)).stk
    (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot output.reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ h)
    (by intro k; cases k <;> simp [state, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init])
    (by intro k; cases k <;> simp [state, finalState, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj; cases j with
        | handoff k => cases k <;> rfl
        | call k => exact (hj k rfl).elim)
  have e2 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done, default, finalState output⟩
      ⟨none, default, finalState output⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label q) = .handoff default := rfl
  simpa only [initial, budget, putH, putCall, List.length_append, hlabel] using (e0.trans e1).trans e2

theorem output (bits : Bits) : finalState bits outputSlot = bits.reverse := rfl

theorem budget_bound {left right : Bits} {W time : ℕ}
    (hl : left.length ≤ W) (hr : right.length ≤ W) :
    budget left right time ≤ 100 * (1 + W) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) time + 1 := by
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    left.reverse right.reverse (by simpa using hl) (by simpa using hr)
  have hc : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (left.length + right.length) time ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) time := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
    omega
  unfold budget
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall

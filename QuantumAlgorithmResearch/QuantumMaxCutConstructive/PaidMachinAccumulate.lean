import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinTerm
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-!
# Generate a Machin term and add it to the original accumulator in one run

The adder's second source is the term producer's physical output stack. No
term codec is supplied as input. The counters/sign and accumulator are still
materialized inputs, and all addition residuals are retained in this subtree.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulate

inductive Slot where
  | term (k : PaidMachinTerm.Slot)
  | addition (k : PaidFractionAdditionFromCodecs.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | term (l : PaidMachinTerm.Label)
  | addition (l : PaidFractionAdditionFromCodecs.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.term default⟩
abbrev Local := PaidMachinTerm.Local × PaidFractionAdditionFromCodecs.Local
instance : Inhabited Local := ⟨(default, default)⟩
instance : Fintype Local := by
  letI : Fintype PaidFractionAdditionFromCodecs.Local := inferInstance
  exact inferInstanceAs (Fintype (PaidMachinTerm.Local × PaidFractionAdditionFromCodecs.Local))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev termInputSlot : Slot := .term (.work .raw)
abbrev accumulatorSlot : Slot := .addition .first
abbrev outputSlot : Slot := .addition PaidFractionAdditionFromCodecs.outputSlot

def additionCode : PaidFractionAdditionFromCodecs.Slot → Slot
  | .second => .term .output
  | k => .addition k
def getTerm (v : Local) := v.1
def putTerm (v : Local) (w : PaidMachinTerm.Local) : Local := (w, v.2)
def getAddition (v : Local) := v.2
def putAddition (v : Local) (w : PaidFractionAdditionFromCodecs.Local) : Local := (v.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .term l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.term Label.term (.addition default)
      getTerm putTerm (PaidMachinTerm.program l)
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt additionCode Label.addition .done
      getAddition putAddition (PaidFractionAdditionFromCodecs.program l)
  | .done => .load (fun _ => default) .halt
def state (term : PaidMachinTerm.Slot → Bits)
    (addition : PaidFractionAdditionFromCodecs.Slot → Bits) : Slot → Bits
  | .term k => term k
  | .addition k => addition k
def initial (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some default, default, state
    (Function.update (fun _ => []) (.work .raw) (PaidMachinTerm.input power odd negative).reverse)
    (Function.update (fun _ => []) .first (RedundantGridTable.encode acc).reverse)⟩
def finalState (acc item : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (fun _ => []) (PaidFractionAdditionFromCodecs.finalState acc item)
def budget (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidMachinTerm.budget power odd + PaidFractionAdditionFromCodecs.budget acc
    (RedundantMachinRecurrence.termData negative power odd hp ho) + 1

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

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

theorem additionCode_inj : Function.Injective additionCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [additionCode]

theorem source_exec (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial power odd negative acc)
      ⟨none, default, finalState acc
        (RedundantMachinRecurrence.termData negative power odd hp ho)⟩
      (budget power odd negative hp ho acc) := by
  let item := RedundantMachinRecurrence.termData negative power odd hp ho
  let S := state
    (Function.update (fun _ => []) PaidMachinTerm.Slot.output (RedundantGridTable.encode item).reverse)
    (Function.update (fun _ => []) PaidFractionAdditionFromCodecs.Slot.first
      (RedundantGridTable.encode acc).reverse)
  have et := lift Slot.term (fun _ _ h => Slot.term.inj h) Label.term (.addition default)
    getTerm putTerm (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinTerm.program (fun _ => rfl) default (initial power odd negative acc).stk S
    (TM2.init (.work .raw) (PaidMachinTerm.input power odd negative).reverse : PaidMachinTerm.Config).stk
    (Function.update (fun _ => []) PaidMachinTerm.Slot.output
      (PaidMachinTerm.output power odd negative).reverse) default default _
    (PaidMachinTerm.source_exec power odd negative)
    (by intro k; rfl)
    (by intro k; simp only [S, state, PaidMachinTerm.output_termData power odd negative hp ho, item])
    (by intro j hj; cases j with
      | term k => exact (hj k rfl).elim
      | addition k => rfl)
  have ea := lift additionCode additionCode_inj Label.addition .done
    getAddition putAddition (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFromCodecs.program (fun _ => rfl) default S (finalState acc item)
    (PaidFractionAdditionFromCodecs.initial acc item).stk
    (PaidFractionAdditionFromCodecs.finalState acc item) default default _
    (PaidFractionAdditionFromCodecs.source_exec acc item)
    (by
      intro k
      cases k <;> simp [S, additionCode, state, PaidFractionAdditionFromCodecs.initial,
        PaidFractionAdditionFromCodecs.state]
      cases ‹Bool› <;> rfl)
    (by
      intro k
      cases k <;> simp [finalState, additionCode, state,
        PaidFractionAdditionFromCodecs.finalState, PaidFractionAdditionFromCodecs.state])
    (by
      intro j hj
      cases j with
      | term k =>
        have hk : k ≠ .output := by intro h; subst k; exact hj .second rfl
        simp [S, finalState, state, hk]
      | addition k =>
        cases k with
        | first => exact (hj .first rfl).elim
        | second => rfl
        | temp b => exact (hj (.temp b) rfl).elim
        | addition k => exact (hj (.addition k) rfl).elim)
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState acc item⟩
      ⟨none, default, finalState acc item⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .term default := rfl
  simpa only [initial, putTerm, putAddition, getTerm, getAddition, budget, item, hlabel] using
    (et.trans ea).trans ef

theorem output (acc item : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState acc item outputSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add acc item)).reverse :=
  PaidFractionAdditionFromCodecs.output acc item

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulate

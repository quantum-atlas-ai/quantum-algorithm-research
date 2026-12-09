import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Add two materialized fraction codecs in one paid finite program.

The handoff consumes both input tapes and writes directly to the full addition
pipeline's raw input. Every addition residual is retained in the final state.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs

inductive Slot where
  | first | second | temp (bank : Bool)
  | addition (k : PaidFractionAdditionFullPipeline.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | addition (l : PaidFractionAdditionFullPipeline.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.handoff default⟩
abbrev Local := PaidFractionMultiplicationAdditionHandoff.Local × PaidFractionAdditionFullPipeline.Local
instance : Inhabited Local := ⟨(default, default)⟩
instance : Fintype Local := by
  letI : Fintype PaidFractionAdditionFullPipeline.Local := inferInstance
  exact inferInstanceAs (Fintype (PaidFractionMultiplicationAdditionHandoff.Local ×
    PaidFractionAdditionFullPipeline.Local))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawKey : PaidFractionAdditionFullPipeline.Slot :=
  .pipe (.product (PaidFractionAdditionProducts.Slot.work
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
abbrev firstSlot : Slot := .first
abbrev secondSlot : Slot := .second
abbrev outputSlot : Slot := .addition (.emit .output)

def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .first
  | .second => .second
  | .tempFirst => .temp false
  | .tempSecond => .temp true
  | .input => .addition rawKey
def getHandoff (v : Local) := v.1
def putHandoff (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := (w, v.2)
def getAddition (v : Local) := v.2
def putAddition (v : Local) (w : PaidFractionAdditionFullPipeline.Local) : Local := (v.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .handoff l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff (.addition default)
      getHandoff putHandoff (PaidFractionMultiplicationAdditionHandoff.program l)
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.addition Label.addition .done
      getAddition putAddition (PaidFractionAdditionFullPipeline.program l)
  | .done => .load (fun _ => default) .halt

def state (first second tempFirst tempSecond : Bits)
    (addition : PaidFractionAdditionFullPipeline.Slot → Bits) : Slot → Bits
  | .first => first
  | .second => second
  | .temp false => tempFirst
  | .temp true => tempSecond
  | .addition k => addition k
def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some default, default, state (RedundantGridTable.encode x).reverse
    (RedundantGridTable.encode y).reverse [] [] (fun _ => [])⟩
def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state [] [] [] [] (PaidFractionAdditionFullPipeline.outputOfFractions x y)
def budget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (RedundantGridTable.encode x).reverse (RedundantGridTable.encode y).reverse +
    PaidFractionAdditionFullPipeline.budgetOfFractions x y + 1
def inputBudget (b c : ℕ) : ℕ :=
  100 * (8 * b + 8 * c + 25) ^ 2 +
    524000000 * (8 * b + 8 * c + 25) ^ 3 + 11

theorem budget_bound {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    budget x y ≤ inputBudget b c := by
  have hxlen := RedundantGridTable.encode_length hx
  have hylen := RedundantGridTable.encode_length hy
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (L := 8 * b + 8 * c + 24) (RedundantGridTable.encode x).reverse
    (RedundantGridTable.encode y).reverse
    (by simp only [List.length_reverse]; omega)
    (by simp only [List.length_reverse]; omega)
  have he : 1 + (8 * b + 8 * c + 24) = 8 * b + 8 * c + 25 := by omega
  rw [he] at hh
  have ha := PaidFractionAdditionFullPipeline.budgetOfFractions_bound hx hy
  unfold budget inputBudget
  omega

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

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


private theorem handoffCode_inj : Function.Injective handoffCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [handoffCode]

theorem handoff_exec (first second : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.handoff default), default, state first second [] [] (fun _ => [])⟩
      ⟨some (.addition default), default, state [] [] [] []
        (Function.update (fun _ => []) rawKey (second ++ first))⟩
      (PaidFractionMultiplicationAdditionHandoff.handoffBudget first second) := by
  refine lift handoffCode handoffCode_inj Label.handoff (.addition default)
    getHandoff putHandoff (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default
    (state first second [] [] (fun _ => []))
    (state [] [] [] [] (Function.update (fun _ => []) rawKey (second ++ first)))
    (PaidFractionMultiplicationAdditionHandoff.state first second [] [] [])
    (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (second ++ first))
    default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec first second)
    ?_ ?_ ?_
  · intro k
    cases k <;> rfl
  · intro k
    cases k <;> simp [state, handoffCode, PaidFractionMultiplicationAdditionHandoff.state]
  · intro j hj
    cases j with
    | first => exact (hj .first rfl).elim
    | second => exact (hj .second rfl).elim
    | temp bank => cases bank <;> rfl
    | addition k =>
      have hk : k ≠ rawKey := by intro h; subst k; exact hj .input rfl
      simp [state, Function.update_of_ne hk]

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y)
      ⟨none, default, finalState x y⟩ (budget x y) := by
  let X := (RedundantGridTable.encode x).reverse
  let Y := (RedundantGridTable.encode y).reverse
  let S := state [] [] [] [] (Function.update (fun _ => []) rawKey
    (PaidFractionAdditionFullPipeline.inputOfFractions x y))
  have he : Y ++ X = PaidFractionAdditionFullPipeline.inputOfFractions x y := by
    simp [X, Y, PaidFractionAdditionFullPipeline.inputOfFractions, List.reverse_append]
  have eh : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y) ⟨some (.addition default), default, S⟩
      (PaidFractionMultiplicationAdditionHandoff.handoffBudget X Y) := by
    have hlabel : (default : Label) = .handoff default := rfl
    simpa only [initial, X, Y, he, S, hlabel] using handoff_exec X Y
  have ea := lift Slot.addition (by intro a b h; cases h; rfl) Label.addition .done
    getAddition putAddition (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFullPipeline.program (fun _ => rfl) default S (finalState x y)
    (Function.update (fun _ => []) rawKey (PaidFractionAdditionFullPipeline.inputOfFractions x y))
    (PaidFractionAdditionFullPipeline.outputOfFractions x y) default default _
    (PaidFractionAdditionFullPipeline.source_exec_budget_fractions x y)
    (by intro k; rfl) (by intro k; rfl)
    (by intro j hj; cases j with
      | first | second => rfl
      | temp bank => cases bank <;> rfl
      | addition k => exact (hj k rfl).elim)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState x y⟩
      ⟨none, default, finalState x y⟩ 1 := ⟨1, rfl, le_rfl⟩
  simpa only [budget, X, Y, putAddition] using (eh.trans ea).trans done

theorem output (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y outputSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y)).reverse :=
  PaidFractionAdditionFullPipeline.outputOfFractions_encode_add x y

theorem final_input_empty (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y firstSlot = [] ∧ finalState x y secondSlot = [] := ⟨rfl, rfl⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs

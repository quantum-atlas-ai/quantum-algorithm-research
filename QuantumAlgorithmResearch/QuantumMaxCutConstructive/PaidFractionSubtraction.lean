import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Physical subtraction from two preserved fraction codecs.

The second input is actually negated, the first is copied without consuming its
source, and the two physical outputs are handed to the full addition program.
The addition workspace is retained exactly as returned by that program.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction

inductive Slot where
  | negation (k : PaidFractionNegation.Slot)
  | addition (k : PaidFractionAdditionFullPipeline.Slot)
  | source | restore | staging | first | temp (bank : Bool)
  deriving DecidableEq, Fintype
inductive Label where
  | negation (l : PaidFractionNegation.Label)
  | copy (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.Label)
  | transfer (l : Fin 1)
  | handoff (l : PaidFractionMultiplicationAdditionHandoff.Label)
  | addition (l : PaidFractionAdditionFullPipeline.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.negation default⟩
abbrev Local := PaidFractionNegation.Local × Symbol × PaidFractionAdditionFullPipeline.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

abbrev rawKey : PaidFractionAdditionFullPipeline.Slot :=
  .pipe (.product (PaidFractionAdditionProducts.Slot.work
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))
abbrev outputSlot : Slot := .addition (.emit .output)
abbrev sourceXSlot : Slot := .source
abbrev sourceYSlot : Slot := .negation .source
def copyCode : Fin 3 → Slot | 0 => .source | 1 => .restore | _ => .staging
def transferCode : Fin 2 → Slot | 0 => .staging | _ => .first
def handoffCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
  | .first => .first
  | .second => .negation .output
  | .tempFirst => .temp false
  | .tempSecond => .temp true
  | .input => .addition rawKey
def getNegation (v : Local) := v.1
def putNegation (v : Local) (w : PaidFractionNegation.Local) : Local := (w, v.2)
def getIO (v : Local) : Symbol := v.2.1
def putIO (v : Local) (w : Symbol) : Local := (v.1, w, v.2.2)
def getAddition (v : Local) := v.2.2
def putAddition (v : Local) (w : PaidFractionAdditionFullPipeline.Local) : Local :=
  (v.1, v.2.1, w)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .negation l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.negation Label.negation (.copy .emit)
      getNegation putNegation (PaidFractionNegation.program l)
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.transfer 0)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program l)
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.handoff default)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .handoff l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handoffCode Label.handoff (.addition default)
      getIO putIO (PaidFractionMultiplicationAdditionHandoff.program l)
  | .addition l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.addition Label.addition .done
      getAddition putAddition (PaidFractionAdditionFullPipeline.program l)
  | .done => .load (fun _ => default) .halt

def state (source restore staging first : Bits)
    (negation : PaidFractionNegation.Slot → Bits)
    (addition : PaidFractionAdditionFullPipeline.Slot → Bits) (temp : Bool → Bits) :
    Slot → Bits
  | .source => source
  | .restore => restore
  | .staging => staging
  | .first => first
  | .negation k => negation k
  | .addition k => addition k
  | .temp bank => temp bank
def initial (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some default, default, state (RedundantGridTable.encode x).reverse [] [] []
    (PaidFractionNegation.initial y).stk (fun _ => []) (fun _ => [])⟩
def negationCleared (y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidFractionNegation.Slot → Bits :=
  Function.update (PaidFractionNegation.finalState y) .output []
def finalState (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (RedundantGridTable.encode x).reverse [] [] [] (negationCleared y)
    (PaidFractionAdditionFullPipeline.outputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))
    (fun _ => [])
def copyBudget (bits : Bits) : ℕ := bits.length * (5 * bits.length + 12) + 7
def transferBudget (bits : Bits) : ℕ := bits.length * (2 * bits.length + 5) + 3
def budget (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidFractionNegation.budget y + copyBudget (RedundantGridTable.encode x).reverse +
    transferBudget (RedundantGridTable.encode x).reverse +
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (RedundantGridTable.encode x).reverse (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)).reverse +
    PaidFractionAdditionFullPipeline.budgetOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) + 1

def inputBudget (b c : ℕ) : ℕ :=
  10135 * (8 * b + 8 * c + 25) ^ 2 +
    524000000 * (8 * b + 8 * c + 25) ^ 3 + 11

theorem budget_bound {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    budget x y ≤ inputBudget b c := by
  let M := 8 * b + 8 * c + 25
  have hneg := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound hy
  have hxlen := RedundantGridTable.encode_length hx
  have hylen := RedundantGridTable.encode_length hy
  have hnlen := RedundantGridTable.encode_length hneg
  have hxl : 1 + (RedundantGridTable.encode x).reverse.length ≤ M := by
    simp only [List.length_reverse]
    dsimp [M]
    omega
  have hyl : 1 + (RedundantGridTable.encode y).length ≤ M := by dsimp [M]; omega
  have hn : PaidFractionNegation.budget y ≤ 10000 * M ^ 2 := by
    exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hyl 2)
  have hc : copyBudget (RedundantGridTable.encode x).reverse ≤ 25 * M ^ 2 := by
    calc
      _ ≤ 25 * (1 + (RedundantGridTable.encode x).reverse.length) ^ 2 := by
        unfold copyBudget
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hxl 2)
  have ht : transferBudget (RedundantGridTable.encode x).reverse ≤ 10 * M ^ 2 := by
    calc
      _ ≤ 10 * (1 + (RedundantGridTable.encode x).reverse.length) ^ 2 := by
        unfold transferBudget
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hxl 2)
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (L := 8 * b + 8 * c + 24) (RedundantGridTable.encode x).reverse
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)).reverse
    (by simp only [List.length_reverse]; omega)
    (by simp only [List.length_reverse]; omega)
  have hM : 1 + (8 * b + 8 * c + 24) = M := by dsimp [M]; omega
  rw [hM] at hh
  have ha := PaidFractionAdditionFullPipeline.budgetOfFractions_bound hx hneg
  unfold budget inputBudget
  dsimp [M] at hn hc ht hh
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

private theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [copyCode] at h ⊢
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [transferCode] at h ⊢
private theorem handoffCode_inj : Function.Injective handoffCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [handoffCode]

theorem source_exec (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial x y)
      ⟨none, default, finalState x y⟩ (budget x y) := by
  let X := (RedundantGridTable.encode x).reverse
  let Y := (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)).reverse
  let S0 := state X [] [] [] (PaidFractionNegation.initial y).stk (fun _ => []) (fun _ => [])
  let S1 := state X [] [] [] (PaidFractionNegation.finalState y) (fun _ => []) (fun _ => [])
  let S2 := state X [] X.reverse [] (PaidFractionNegation.finalState y) (fun _ => []) (fun _ => [])
  let S3 := state X [] [] X (PaidFractionNegation.finalState y) (fun _ => []) (fun _ => [])
  let S4 := state X [] [] [] (negationCleared y)
    (Function.update (fun _ => []) rawKey
      (PaidFractionAdditionFullPipeline.inputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))) (fun _ => [])
  let S5 := finalState x y
  have en := lift Slot.negation (by intro a b h; cases h; rfl) Label.negation (.copy .emit)
    getNegation putNegation (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionNegation.program (fun _ => rfl) default S0 S1
    (PaidFractionNegation.initial y).stk (PaidFractionNegation.finalState y) default default
    (PaidFractionNegation.budget y) (PaidFractionNegation.source_exec y)
    (by intro k; rfl) (by intro k; rfl)
    (by intro j hj; cases j with
      | negation k => exact (hj k rfl).elim
      | _ => rfl)
  have ec : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program
      ⟨some .emit, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple X [] []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple X [] X.reverse⟩ (copyBudget X) := by
    refine ⟨2 * X.length + 3, ?_, ?_⟩
    · simpa only [List.append_nil] using (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete X [] none).1
    · simpa only [copyBudget, List.length_nil, mul_zero, add_zero] using
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.copy_complete X [] none).2.le
  have cp := lift copyCode copyCode_inj Label.copy (.transfer 0)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program (fun _ => rfl) default S1 S2
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple X [] []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple X [] X.reverse) .emit none _ ec
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
    (by intro j hj; cases j with
      | source => exact (hj 0 rfl).elim
      | restore => exact (hj 1 rfl).elim
      | staging => exact (hj 2 rfl).elim
      | _ => rfl)
  have et : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram
      ⟨some 0, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair X.reverse []⟩
      ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] X⟩ (transferBudget X) := by
    refine ⟨X.length + 1, ?_, ?_⟩
    · simpa only [List.length_reverse, List.reverse_reverse, List.append_nil]
        using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run X.reverse [] none
    · simpa only [transferBudget, List.length_reverse, List.length_nil, add_zero]
        using (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock X.reverse [] none).le
  have tr := lift transferCode transferCode_inj Label.transfer (.handoff default)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default S2 S3
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair X.reverse []) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] X) 0 none _ et
    (by intro k; fin_cases k <;> rfl) (by intro k; fin_cases k <;> rfl)
    (by intro j hj; cases j with
      | staging => exact (hj 0 rfl).elim
      | first => exact (hj 1 rfl).elim
      | _ => rfl)
  have hout : Y ++ X =
      PaidFractionAdditionFullPipeline.inputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) := by
    simp [X, Y, PaidFractionAdditionFullPipeline.inputOfFractions, List.reverse_append]
  have eh := lift handoffCode handoffCode_inj Label.handoff (.addition default)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default S3 S4
    (PaidFractionMultiplicationAdditionHandoff.state X Y [] [] [])
    (PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] (Y ++ X))
    default default _ (PaidFractionMultiplicationAdditionHandoff.source_exec X Y)
    (by
      intro k
      cases k <;> simp [S3, state, handoffCode, Y,
        PaidFractionMultiplicationAdditionHandoff.state, PaidFractionNegation.finalState,
        PaidFractionNegation.state])
    (by
      intro k
      cases k <;> simp [S4, state, handoffCode, negationCleared, hout,
        PaidFractionMultiplicationAdditionHandoff.state])
    (by
      intro j hj
      cases j with
      | negation k =>
          have hk : k ≠ .output := by intro h; subst k; exact hj .second rfl
          simp [S3, S4, state, negationCleared, Function.update_of_ne hk]
      | addition k =>
          have hk : k ≠ rawKey := by intro h; subst k; exact hj .input rfl
          simp [S3, S4, state, Function.update_of_ne hk]
      | first => exact (hj .first rfl).elim
      | _ => rfl)
  have ea := lift Slot.addition (by intro a b h; cases h; rfl) Label.addition .done
    getAddition putAddition (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionAdditionFullPipeline.program (fun _ => rfl) default S4 S5
    (Function.update (fun _ => []) rawKey
      (PaidFractionAdditionFullPipeline.inputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)))
    (PaidFractionAdditionFullPipeline.outputOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))
    default default _ (PaidFractionAdditionFullPipeline.source_exec_budget_fractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y))
    (by intro k; rfl) (by intro k; rfl)
    (by intro j hj; cases j with
      | addition k => exact (hj k rfl).elim
      | _ => rfl)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, S5⟩
      ⟨none, default, S5⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .negation default := rfl
  simpa only [initial, budget, S0, S5, X, Y, putNegation, putIO, putAddition, hlabel]
    using (((((en.trans cp).trans tr).trans eh).trans ea).trans done)

theorem output (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y outputSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse :=
  PaidFractionAdditionFullPipeline.outputOfFractions_encode_add _ _

theorem sourceX (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y sourceXSlot = (RedundantGridTable.encode x).reverse := rfl

theorem sourceY (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState x y sourceYSlot = (RedundantGridTable.encode y).reverse := by
  simp [finalState, state, negationCleared,
    PaidFractionNegation.finalState, PaidFractionNegation.state]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction

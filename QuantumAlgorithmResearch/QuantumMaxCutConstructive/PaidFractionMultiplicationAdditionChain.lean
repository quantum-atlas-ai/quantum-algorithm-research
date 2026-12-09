import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionSignPipeline
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A checked two-execution chain at the multiplication→addition boundary.

The midpoint is a concrete raw tape: the paid transfer handoff writes it, and
the paid addition pipeline accepts it as its original `TM2.init` input.  This
is a compositional contract before the two children are placed in one outer
program.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionChain
open PaidFractionMultiplication
open PaidFractionMultiplicationAdditionHandoff
open PaidFractionAdditionFullPipeline

abbrev InitialFullSlot : PaidFractionAdditionFullPipeline.Slot :=
  .pipe (.product (PaidFractionAdditionProducts.Slot.work
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))

def scanFoldCost {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (cost : α → α → ℕ) (a : α) : List α → ℕ × α
  | [] => (0, a)
  | b :: bs =>
      let next := RedundantOrder.scanStep score a b
      let tail := scanFoldCost score cost next bs
      (cost a b + tail.1, tail.2)

def scanFoldTrace {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : α) : List α → List (α × α)
  | [] => []
  | b :: bs =>
      let next := RedundantOrder.scanStep score a b
      (a, b) :: scanFoldTrace score next bs

theorem scanFoldTrace_length {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (a : α) (xs : List α) :
    (scanFoldTrace score a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      simp only [scanFoldTrace, List.length_cons]
      rw [ih]

theorem scanFoldCost_fst_eq_trace_sum {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (cost : α → α → ℕ) (a : α) (xs : List α) :
    (scanFoldCost score cost a xs).1 =
      ((scanFoldTrace score a xs).map (fun p => cost p.1 p.2)).sum := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      simp only [scanFoldCost, scanFoldTrace, List.map_cons, List.sum_cons]
      rw [ih]

theorem scanFoldCost_snd {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (cost : α → α → ℕ) (a : α) (xs : List α) :
    (scanFoldCost score cost a xs).2 = RedundantOrder.scanFold score a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change (scanFoldCost score cost (RedundantOrder.scanStep score a b) bs).2 =
        RedundantOrder.scanFold score (RedundantOrder.scanStep score a b) bs
      exact ih _

theorem scanFoldCost_fst_le {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (cost : α → α → ℕ) (a : α) (xs : List α) (C : ℕ)
    (hcost : ∀ x y, cost x y ≤ C) :
    (scanFoldCost score cost a xs).1 ≤ xs.length * C := by
  induction xs generalizing a with
  | nil => simp [scanFoldCost]
  | cons b bs ih =>
      have hb := hcost a b
      have ht := ih (RedundantOrder.scanStep score a b)
      simp only [scanFoldCost, List.length_cons] at ht ⊢
      rw [Nat.add_mul]
      omega

theorem scanFoldTrace_cost_sum_le {α : Type}
    (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac)
    (cost : α → α → ℕ) (a : α) (xs : List α) (C : ℕ)
    (hcost : ∀ x y, cost x y ≤ C) :
    ((scanFoldTrace score a xs).map (fun p => cost p.1 p.2)).sum ≤
      xs.length * C := by
  rw [← scanFoldCost_fst_eq_trace_sum]
  exact scanFoldCost_fst_le score cost a xs C hcost

theorem multiplication_input_length_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x)
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    (PaidFractionMultiplication.input
      x.num.1 x.num.2 x.den.1 x.den.2
      y.num.1 y.num.2 y.den.1 y.den.2).length ≤
      8 * b + 8 * c + 24 := by
  have hx' := RedundantGridTable.encode_length hx
  have hy' := RedundantGridTable.encode_length hy
  simp [PaidFractionMultiplication.input, RedundantGridTable.encode,
    List.length_append] at hx' hy' ⊢
  omega

theorem multiplication_output_length_bound {b c : ℕ}
    {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x)
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    (PaidFractionMultiplication.output
      x.num.1 x.num.2 x.den.1 x.den.2
      y.num.1 y.num.2 y.den.1 y.den.2).length ≤
      32 * b + 32 * c + 100 := by
  have hi := multiplication_input_length_bound hx hy
  have ho := PaidFractionMultiplication.output_length
    x.num.1 x.num.2 x.den.1 x.den.2
    y.num.1 y.num.2 y.den.1 y.den.2
  omega

theorem multiplication_handoff_budget_bound
    {b₁ c₁ b₂ c₂ : ℕ}
    {x₁ y₁ x₂ y₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b₁ x₁)
    (hy₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c₁ y₁)
    (hx₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b₂ x₂)
    (hy₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c₂ y₂) :
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
        (PaidFractionMultiplication.output
          x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
          y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
        (PaidFractionMultiplication.output
          x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
          y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse ≤
      100 * (1 + 32 * (b₁ + c₁ + b₂ + c₂) + 100) ^ 2 := by
  have h₁ := multiplication_output_length_bound hx₁ hy₁
  have h₂ := multiplication_output_length_bound hx₂ hy₂
  have hL₁ :
      (PaidFractionMultiplication.output
        x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
        y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse.length ≤
        32 * (b₁ + c₁ + b₂ + c₂) + 100 := by
    simp only [List.length_reverse]
    omega
  have hL₂ :
      (PaidFractionMultiplication.output
        x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
        y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse.length ≤
        32 * (b₁ + c₁ + b₂ + c₂) + 100 := by
    simp only [List.length_reverse]
    omega
  exact PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound hL₁ hL₂

theorem multiplication_add_chain_budget_bound
    {b₁ c₁ b₂ c₂ : ℕ}
    {x₁ y₁ x₂ y₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b₁ x₁)
    (hy₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c₁ y₁)
    (hx₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b₂ x₂)
    (hy₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c₂ y₂) :
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
        (PaidFractionMultiplication.output
          x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
          y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
        (PaidFractionMultiplication.output
          x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
          y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse +
      PaidFractionAdditionFullPipeline.budgetOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂) + 2 ≤
      100 * (1 + 32 * (b₁ + c₁ + b₂ + c₂) + 100) ^ 2 +
        524000000 *
          (8 * (b₁ + c₁ + 1) + 8 * (b₂ + c₂ + 1) + 25) ^ 3 + 12 := by
  have hh := multiplication_handoff_budget_bound hx₁ hy₁ hx₂ hy₂
  have h₁ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx₁ hy₁
  have h₂ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx₂ hy₂
  have ha := PaidFractionAdditionFullPipeline.budgetOfFractions_bound h₁ h₂
  omega

theorem product_add_output_encode (x₁ y₁ x₂ y₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂) (.emit .output) =
      (RedundantGridTable.encode
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂))).reverse := by
  rw [PaidFractionAdditionFullPipeline.outputOfFractions_output]
  simp [PaidFractionAdditionFullPipeline.canonicalOutputOfAdd,
    RedundantGridTable.encode, List.append_assoc]

theorem entry_product_add_output_encode
    (A B : RedundantPellSelection.Qubit) (i j : Fin 2) :
    PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2)) (.emit .output) =
      (RedundantGridTable.encode
        (RedundantPellSelection.entry A B i j)).reverse := by
  rw [product_add_output_encode]
  rfl

theorem squared_output_encode (A B : RedundantPellSelection.Qubit) :
    PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
          (RedundantPellSelection.entry A B 0 0)
          (RedundantPellSelection.entry A B 0 1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
          (RedundantPellSelection.entry A B 1 0)
          (RedundantPellSelection.entry A B 1 1)) (.emit .output) =
      (RedundantGridTable.encode
        (RedundantPellSelection.squared A B)).reverse := by
  rw [PaidFractionAdditionFullPipeline.outputOfFractions_encode_add]
  rfl

theorem squared_final_add_execution_bound
    {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFullPipeline.program
      (TM2.init
        (.pipe (.product (PaidFractionAdditionProducts.Slot.work
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
            (RedundantPellSelection.entry A B 0 0)
            (RedundantPellSelection.entry A B 0 1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
            (RedundantPellSelection.entry A B 1 0)
            (RedundantPellSelection.entry A B 1 1))))
      ⟨none, default,
        PaidFractionAdditionFullPipeline.outputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
            (RedundantPellSelection.entry A B 0 0)
            (RedundantPellSelection.entry A B 0 1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
            (RedundantPellSelection.entry A B 1 0)
            (RedundantPellSelection.entry A B 1 1))⟩
      (524000000 * (128 * b + 128 * c + 441) ^ 3 + 10) := by
  have h00 := RedundantPellSelection.entry_bound hA hB 0 0
  have h01 := RedundantPellSelection.entry_bound hA hB 0 1
  have h10 := RedundantPellSelection.entry_bound hA hB 1 0
  have h11 := RedundantPellSelection.entry_bound hA hB 1 1
  have hl := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound h00 h01
  have hr := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound h10 h11
  have he := PaidFractionAdditionFullPipeline.source_exec_budget_fractions_bound hl hr
  have hEq :
      8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) +
          8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) + 25 =
        128 * b + 128 * c + 441 := by omega
  rw [hEq] at he
  exact he

theorem squared_final_add_output_length_bound
    {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 0 0)
      (RedundantPellSelection.entry A B 0 1)
    let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 1 0)
      (RedundantPellSelection.entry A B 1 1)
    (PaidFractionAdditionFullPipeline.outputOfFractions x y (.emit .output)).length ≤
      128 * b + 128 * c + 444 := by
  dsimp
  have h00 := RedundantPellSelection.entry_bound hA hB 0 0
  have h01 := RedundantPellSelection.entry_bound hA hB 0 1
  have h10 := RedundantPellSelection.entry_bound hA hB 1 0
  have h11 := RedundantPellSelection.entry_bound hA hB 1 1
  have hl := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound h00 h01
  have hr := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound h10 h11
  have ho := PaidFractionAdditionFullPipeline.outputOfFractions_length_bound hl hr
  have hEq :
      8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) +
          8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) + 28 =
        128 * b + 128 * c + 444 := by omega
  rw [hEq] at ho
  exact ho

theorem entry_pair_add_chain (A B : RedundantPellSelection.Qubit)
    (i₁ j₁ i₂ j₂ : Fin 2) :
    let e₁ := RedundantPellSelection.entry A B i₁ j₁
    let e₂ := RedundantPellSelection.entry A B i₂ j₂
    let p₁ := PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).1 (B i₁ j₁).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).1 (B i₁ j₁).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).2 (B i₁ j₁).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).2 (B i₁ j₁).2)) (.emit .output)
    let p₂ := PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).1 (B i₂ j₂).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).1 (B i₂ j₂).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).2 (B i₂ j₂).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).2 (B i₂ j₂).2)) (.emit .output)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionMultiplicationAdditionHandoff.program
        ⟨some (.transfer .firstToTemp 0), default,
          PaidFractionMultiplicationAdditionHandoff.state p₁ p₂ [] [] []⟩
        ⟨none, default,
          PaidFractionMultiplicationAdditionHandoff.state [] [] [] []
            (PaidFractionAdditionFullPipeline.inputOfFractions e₁ e₂)⟩
        (PaidFractionMultiplicationAdditionHandoff.handoffBudget p₁ p₂) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFullPipeline.program
        (TM2.init
          (.pipe (.product (PaidFractionAdditionProducts.Slot.work
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw))))
          (PaidFractionAdditionFullPipeline.inputOfFractions e₁ e₂))
        ⟨none, default, PaidFractionAdditionFullPipeline.outputOfFractions e₁ e₂⟩
        (PaidFractionAdditionFullPipeline.budgetOfFractions e₁ e₂) := by
  dsimp
  constructor
  · have h1 := entry_product_add_output_encode A B i₁ j₁
    have h2 := entry_product_add_output_encode A B i₂ j₂
    have h := PaidFractionMultiplicationAdditionHandoff.source_exec
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).1 (B i₁ j₁).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).1 (B i₁ j₁).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).2 (B i₁ j₁).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₁ j₁).2 (B i₁ j₁).2)) (.emit .output))
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).1 (B i₂ j₂).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).1 (B i₂ j₂).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).2 (B i₂ j₂).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i₂ j₂).2 (B i₂ j₂).2)) (.emit .output))
    simpa only [PaidFractionMultiplicationAdditionHandoff.state,
      PaidFractionAdditionFullPipeline.inputOfFractions, List.reverse_append, h1, h2]
      using h
  · exact PaidFractionAdditionFullPipeline.source_exec_budget_fractions _ _

theorem multiplication_add_chain (x₁ y₁ x₂ y₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    ∃ input : Bits,
      input = PaidFractionAdditionFullPipeline.inputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionMultiplicationAdditionHandoff.program
        ⟨some (.transfer .firstToTemp 0), default,
          PaidFractionMultiplicationAdditionHandoff.state
            (PaidFractionMultiplication.output
              x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
              y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
            (PaidFractionMultiplication.output
              x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
              y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse [] [] []⟩
        ⟨none, default,
          PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] input⟩
        (PaidFractionMultiplicationAdditionHandoff.handoffBudget
          (PaidFractionMultiplication.output
            x₁.num.1 x₁.num.2 x₁.den.1 x₁.den.2
            y₁.num.1 y₁.num.2 y₁.den.1 y₁.den.2).reverse
          (PaidFractionMultiplication.output
            x₂.num.1 x₂.num.2 x₂.den.1 x₂.den.2
            y₂.num.1 y₂.num.2 y₂.den.1 y₂.den.2).reverse) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFullPipeline.program
        (TM2.init InitialFullSlot input)
        ⟨none, default,
          PaidFractionAdditionFullPipeline.outputOfFractions
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂)⟩
        (PaidFractionAdditionFullPipeline.budgetOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂)) := by
  let input := PaidFractionAdditionFullPipeline.inputOfFractions
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂)
  refine ⟨input, rfl, ?_, ?_⟩
  · simpa only [input] using
      (PaidFractionMultiplicationAdditionHandoff.multiplication_outputs_exec
        x₁ y₁ x₂ y₂)
  · exact PaidFractionAdditionFullPipeline.source_exec_budget_fractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₁ y₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x₂ y₂)

theorem entry_product_add_chain (A B : RedundantPellSelection.Qubit)
    (i j : Fin 2) :
    let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1
    let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2
    ∃ input : Bits,
      input = PaidFractionAdditionFullPipeline.inputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionMultiplicationAdditionHandoff.program
        ⟨some (.transfer .firstToTemp 0), default,
          PaidFractionMultiplicationAdditionHandoff.state
            (PaidFractionMultiplication.output
              x.num.1 x.num.2 x.den.1 x.den.2
              x.num.1 x.num.2 x.den.1 x.den.2).reverse
            (PaidFractionMultiplication.output
              y.num.1 y.num.2 y.den.1 y.den.2
              y.num.1 y.num.2 y.den.1 y.den.2).reverse [] [] []⟩
        ⟨none, default,
          PaidFractionMultiplicationAdditionHandoff.state [] [] [] [] input⟩
        (PaidFractionMultiplicationAdditionHandoff.handoffBudget
          (PaidFractionMultiplication.output
            x.num.1 x.num.2 x.den.1 x.den.2
            x.num.1 x.num.2 x.den.1 x.den.2).reverse
          (PaidFractionMultiplication.output
            y.num.1 y.num.2 y.den.1 y.den.2
            y.num.1 y.num.2 y.den.1 y.den.2).reverse) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFullPipeline.program
        (TM2.init InitialFullSlot input)
        ⟨none, default,
          PaidFractionAdditionFullPipeline.outputOfFractions
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)⟩
        (PaidFractionAdditionFullPipeline.budgetOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)) := by
  dsimp
  simpa using
    (multiplication_add_chain
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2))

theorem entry_product_add_chain_budget_bound
    {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (i j : Fin 2) :
    let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1
    let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
        (PaidFractionMultiplication.output
          x.num.1 x.num.2 x.den.1 x.den.2
          x.num.1 x.num.2 x.den.1 x.den.2).reverse
        (PaidFractionMultiplication.output
          y.num.1 y.num.2 y.den.1 y.den.2
          y.num.1 y.num.2 y.den.1 y.den.2).reverse +
      PaidFractionAdditionFullPipeline.budgetOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y) + 2 ≤
      100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12 := by
  dsimp
  have hx := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA i j).1 (hB i j).1
  have hy := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA i j).2 (hB i j).2
  have h := multiplication_add_chain_budget_bound hx hx hy hy
  have hEq1 :
      1 + 32 * ((b + c + 2) + (b + c + 2) + (b + c + 2) + (b + c + 2)) + 100 =
        128 * b + 128 * c + 357 := by omega
  have hEq2 :
      8 * ((b + c + 2) + (b + c + 2) + 1) +
          8 * ((b + c + 2) + (b + c + 2) + 1) + 25 =
        32 * b + 32 * c + 105 := by omega
  rw [hEq1, hEq2] at h
  exact h

def entryChainBudget (A B : RedundantPellSelection.Qubit) (i j : Fin 2) : ℕ :=
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2
  PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (PaidFractionMultiplication.output
        x.num.1 x.num.2 x.den.1 x.den.2
        x.num.1 x.num.2 x.den.1 x.den.2).reverse
      (PaidFractionMultiplication.output
        y.num.1 y.num.2 y.den.1 y.den.2
        y.num.1 y.num.2 y.den.1 y.den.2).reverse +
    PaidFractionAdditionFullPipeline.budgetOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y) + 2

def squaredFinalAdditionBudget (A B : RedundantPellSelection.Qubit) : ℕ :=
  PaidFractionAdditionFullPipeline.budgetOfFractions
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 0 0)
      (RedundantPellSelection.entry A B 0 1))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 1 0)
      (RedundantPellSelection.entry A B 1 1))

theorem squared_staged_budget_bound
    {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    entryChainBudget A B 0 0 + entryChainBudget A B 0 1 +
      entryChainBudget A B 1 0 + entryChainBudget A B 1 1 +
      PaidFractionMultiplicationAdditionHandoff.handoffBudget
        (PaidFractionAdditionFullPipeline.outputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)) (.emit .output))
        (PaidFractionAdditionFullPipeline.outputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)) (.emit .output)) +
      PaidFractionMultiplicationAdditionHandoff.handoffBudget
        (PaidFractionAdditionFullPipeline.outputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)) (.emit .output))
        (PaidFractionAdditionFullPipeline.outputOfFractions
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1))
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)) (.emit .output)) +
      squaredFinalAdditionBudget A B ≤
      4 * (100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12) +
      200 * (1 + 32 * b + 32 * c + 108) ^ 2 +
      524000000 * (128 * b + 128 * c + 441) ^ 3 + 10 := by
  have h00 := entry_product_add_chain_budget_bound hA hB 0 0
  have h01 := entry_product_add_chain_budget_bound hA hB 0 1
  have h10 := entry_product_add_chain_budget_bound hA hB 1 0
  have h11 := entry_product_add_chain_budget_bound hA hB 1 1
  have he00 := RedundantPellSelection.entry_bound hA hB 0 0
  have he01 := RedundantPellSelection.entry_bound hA hB 0 1
  have he10 := RedundantPellSelection.entry_bound hA hB 1 0
  have he11 := RedundantPellSelection.entry_bound hA hB 1 1
  have hx00 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 0 0).1 (hB 0 0).1
  have hy00 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 0 0).2 (hB 0 0).2
  have hx01 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 0 1).1 (hB 0 1).1
  have hy01 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 0 1).2 (hB 0 1).2
  have hx10 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 1 0).1 (hB 1 0).1
  have hy10 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 1 0).2 (hB 1 0).2
  have hx11 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 1 1).1 (hB 1 1).1
  have hy11 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA 1 1).2 (hB 1 1).2
  have hp00 := PaidFractionAdditionFullPipeline.outputOfFractions_length_bound
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx00 hx00) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy00 hy00)
  have hp01 := PaidFractionAdditionFullPipeline.outputOfFractions_length_bound
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx01 hx01) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy01 hy01)
  have hp10 := PaidFractionAdditionFullPipeline.outputOfFractions_length_bound
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx10 hx10) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy10 hy10)
  have hp11 := PaidFractionAdditionFullPipeline.outputOfFractions_length_bound
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx11 hx11) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy11 hy11)
  have hp00' :
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)) (.emit .output)).length ≤
        32 * b + 32 * c + 108 := by
    calc
      _ ≤ 8 * (b + c + 2 + (b + c + 2) + 1) +
          8 * (b + c + 2 + (b + c + 2) + 1) + 28 := hp00
      _ ≤ 32 * b + 32 * c + 108 := by omega
  have hp01' :
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)) (.emit .output)).length ≤
        32 * b + 32 * c + 108 := by
    calc
      _ ≤ 8 * (b + c + 2 + (b + c + 2) + 1) +
          8 * (b + c + 2 + (b + c + 2) + 1) + 28 := hp01
      _ ≤ 32 * b + 32 * c + 108 := by omega
  have hp10' :
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)) (.emit .output)).length ≤
        32 * b + 32 * c + 108 := by
    calc
      _ ≤ 8 * (b + c + 2 + (b + c + 2) + 1) +
          8 * (b + c + 2 + (b + c + 2) + 1) + 28 := hp10
      _ ≤ 32 * b + 32 * c + 108 := by omega
  have hp11' :
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)) (.emit .output)).length ≤
        32 * b + 32 * c + 108 := by
    calc
      _ ≤ 8 * (b + c + 2 + (b + c + 2) + 1) +
          8 * (b + c + 2 + (b + c + 2) + 1) + 28 := hp11
      _ ≤ 32 * b + 32 * c + 108 := by omega
  have hpair := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)) (.emit .output))
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)) (.emit .output)) hp00' hp01'
  have hpair10 := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)) (.emit .output))
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)) (.emit .output)) hp10' hp11'
  have hl := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound he00 he01
  have hr := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound he10 he11
  have hfinal := PaidFractionAdditionFullPipeline.budgetOfFractions_bound hl hr
  have hfinalEq :
      8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) +
          8 * (4 * b + 4 * c + 12 + (4 * b + 4 * c + 12) + 2) + 25 =
        128 * b + 128 * c + 441 := by omega
  rw [hfinalEq] at hfinal
  have h00' : entryChainBudget A B 0 0 ≤
      100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12 := by
    simpa [entryChainBudget] using h00
  have h01' : entryChainBudget A B 0 1 ≤
      100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12 := by
    simpa [entryChainBudget] using h01
  have h10' : entryChainBudget A B 1 0 ≤
      100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12 := by
    simpa [entryChainBudget] using h10
  have h11' : entryChainBudget A B 1 1 ≤
      100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12 := by
    simpa [entryChainBudget] using h11
  have hpair' := hpair
  have hpair10' := hpair10
  have hfinal' : squaredFinalAdditionBudget A B ≤
      524000000 * (128 * b + 128 * c + 441) ^ 3 + 10 := by
    simpa [squaredFinalAdditionBudget] using hfinal
  norm_num [Nat.mul_add, Nat.add_mul] at *
  nlinarith

def squaredStagedBudget (A B : RedundantPellSelection.Qubit) : ℕ :=
  entryChainBudget A B 0 0 + entryChainBudget A B 0 1 +
    entryChainBudget A B 1 0 + entryChainBudget A B 1 1 +
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).1 (B 0 0).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 0).2 (B 0 0).2)) (.emit .output))
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).1 (B 0 1).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 0 1).2 (B 0 1).2)) (.emit .output)) +
    PaidFractionMultiplicationAdditionHandoff.handoffBudget
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).1 (B 1 0).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 0).2 (B 1 0).2)) (.emit .output))
      (PaidFractionAdditionFullPipeline.outputOfFractions
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).1 (B 1 1).1))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A 1 1).2 (B 1 1).2)) (.emit .output)) +
    squaredFinalAdditionBudget A B

def scoreStagedBudget (b k : ℕ) : ℕ :=
  let g := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
  4 * (100 * (128 * b + 128 * g + 357) ^ 2 +
      524000000 * (32 * b + 32 * g + 105) ^ 3 + 12) +
    200 * (1 + 32 * b + 32 * g + 108) ^ 2 +
    524000000 * (128 * b + 128 * g + 441) ^ 3 + 10

theorem squared_staged_budget_bound_def
    {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) :
    squaredStagedBudget A B ≤
      4 * (100 * (128 * b + 128 * c + 357) ^ 2 +
        524000000 * (32 * b + 32 * c + 105) ^ 3 + 12) +
      200 * (1 + 32 * b + 32 * c + 108) ^ 2 +
      524000000 * (128 * b + 128 * c + 441) ^ 3 + 10 := by
  simpa [squaredStagedBudget] using squared_staged_budget_bound hA hB

theorem candidate_squared_staged_budget_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (i : PellRationalSelection.Index k) :
    squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) ≤ scoreStagedBudget b k := by
  have hB : RedundantPellSelection.MatrixBound
      (RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))
      (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1)) :=
    RedundantPellSelection.signed_bound
      (fun u v => RedundantGridTable.certified_bound k i.1 u v) i.2
  simpa [scoreStagedBudget] using
    (squared_staged_budget_bound_def hA hB)

theorem candidate_squared_output_length_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (i : PellRationalSelection.Index k) :
    (PaidFractionAdditionFullPipeline.outputOfFractions
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
        (RedundantPellSelection.entry A
          (RedundantPellSelection.signed i.2
            (RedundantGridTable.certifiedTable k i.1)) 0 0)
        (RedundantPellSelection.entry A
          (RedundantPellSelection.signed i.2
            (RedundantGridTable.certifiedTable k i.1)) 0 1))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
        (RedundantPellSelection.entry A
          (RedundantPellSelection.signed i.2
            (RedundantGridTable.certifiedTable k i.1)) 1 0)
        (RedundantPellSelection.entry A
          (RedundantPellSelection.signed i.2
            (RedundantGridTable.certifiedTable k i.1)) 1 1)) (.emit .output)).length ≤
      128 * b +
        128 * RedundantGridTable.gridPolynomial (PellGateParameters.denominator k) + 444 := by
  have hB : RedundantPellSelection.MatrixBound
      (RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))
      (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1)) :=
    RedundantPellSelection.signed_bound
      (fun u v => RedundantGridTable.certified_bound k i.1 u v) i.2
  simpa using squared_final_add_output_length_bound hA hB

theorem candidate_squared_contract
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (i : PellRationalSelection.Index k) :
    let B := RedundantPellSelection.signed i.2
      (RedundantGridTable.certifiedTable k i.1)
    let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 0 0)
      (RedundantPellSelection.entry A B 0 1)
    let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A B 1 0)
      (RedundantPellSelection.entry A B 1 1)
    PaidFractionAdditionFullPipeline.outputOfFractions x y (.emit .output) =
        (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse ∧
      (PaidFractionAdditionFullPipeline.outputOfFractions x y (.emit .output)).length ≤
        128 * b + 128 * RedundantGridTable.gridPolynomial
          (PellGateParameters.denominator k) + 444 ∧
      squaredStagedBudget A B ≤ scoreStagedBudget b k := by
  dsimp
  refine ⟨squared_output_encode A _, ?_, ?_⟩
  · exact candidate_squared_output_length_bound hA i
  · exact candidate_squared_staged_budget_bound hA i

theorem candidate_pair_staged_sign_budget_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) +
      squaredStagedBudget A
        (RedundantPellSelection.signed j.2
          (RedundantGridTable.certifiedTable k j.1)) +
      PaidFractionAdditionSignPipeline.combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)) ≤
      2 * scoreStagedBudget b k +
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) := by
  have hi := candidate_squared_staged_budget_bound hA i
  have hj := candidate_squared_staged_budget_bound hA j
  have hs := PaidFractionAdditionSignPipeline.scoreDifference_combinedBudget_bound
    k A hA i j
  omega

theorem candidate_pair_sign_source_exec (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionSignPipeline.program
      (TM2.init
        (PaidFractionAdditionSignPipeline.Slot.full
          (PaidFractionAdditionFullPipeline.Slot.pipe (.product
            (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))))
      ⟨none, default, PaidFractionAdditionSignPipeline.scoreDifferenceOutputState k A i j⟩
      (PaidFractionAdditionSignPipeline.combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))) :=
  PaidFractionAdditionSignPipeline.scoreDifference_source_exec k A i j

theorem candidate_pair_sign_source_exec_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionSignPipeline.program
      (TM2.init
        (PaidFractionAdditionSignPipeline.Slot.full
          (PaidFractionAdditionFullPipeline.Slot.pipe (.product
            (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))))
      ⟨none, default, PaidFractionAdditionSignPipeline.scoreDifferenceOutputState k A i j⟩
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) := by
  have h := candidate_pair_sign_source_exec k A i j
  have hb := PaidFractionAdditionSignPipeline.scoreDifference_combinedBudget_bound
    k A hA i j
  exact h.mono hb

theorem candidate_pair_sign_spec (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i j : PellRationalSelection.Index k) :
    RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i j).num.1
        (RedundantPellSelection.difference k A i j).num.2
        (RedundantPellSelection.difference k A i j).den.1
        (RedundantPellSelection.difference k A i j).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k) j) :=
  PaidFractionAdditionFullPipeline.scoreDifference_sign_spec k A i j

theorem selected_pair_sign_spec (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i : PellRationalSelection.Index k) :
    RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.2
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k)
          (RedundantPellSelection.selected k A)) :=
  candidate_pair_sign_spec k A i (RedundantPellSelection.selected k A)

theorem selected_pair_sign_source_exec_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i : PellRationalSelection.Index k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionSignPipeline.program
      (TM2.init
        (PaidFractionAdditionSignPipeline.Slot.full
          (PaidFractionAdditionFullPipeline.Slot.pipe (.product
            (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg
            (RedundantPellSelection.scores k A (RedundantPellSelection.selected k A)))))
      ⟨none, default,
        PaidFractionAdditionSignPipeline.scoreDifferenceOutputState k A i
          (RedundantPellSelection.selected k A)⟩
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) :=
  candidate_pair_sign_source_exec_bound k A hA i (RedundantPellSelection.selected k A)

theorem selected_pair_sign_contract {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i : PellRationalSelection.Index k) :
    (squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) +
      squaredStagedBudget A
        (RedundantPellSelection.signed
          (RedundantPellSelection.selected k A).2
          (RedundantGridTable.certifiedTable k
            (RedundantPellSelection.selected k A).1)) +
      PaidFractionAdditionSignPipeline.combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg
          (RedundantPellSelection.scores k A
            (RedundantPellSelection.selected k A))) ≤
      2 * scoreStagedBudget b k +
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)) ∧
    (RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.2
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k)
          (RedundantPellSelection.selected k A))) := by
  exact ⟨candidate_pair_staged_sign_budget_bound hA i
      (RedundantPellSelection.selected k A),
    selected_pair_sign_spec k A i⟩

def selectedPairSignFullContract (b : ℕ) (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (i : PellRationalSelection.Index k) : Prop :=
    (squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) +
      squaredStagedBudget A
        (RedundantPellSelection.signed
          (RedundantPellSelection.selected k A).2
          (RedundantGridTable.certifiedTable k
            (RedundantPellSelection.selected k A).1)) +
      PaidFractionAdditionSignPipeline.combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg
          (RedundantPellSelection.scores k A
            (RedundantPellSelection.selected k A))) ≤
      2 * scoreStagedBudget b k +
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)) ∧
    (RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).num.2
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.1
        (RedundantPellSelection.difference k A i
          (RedundantPellSelection.selected k A)).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k)
          (RedundantPellSelection.selected k A)) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionSignPipeline.program
      (TM2.init
        (PaidFractionAdditionSignPipeline.Slot.full
          (PaidFractionAdditionFullPipeline.Slot.pipe (.product
            (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg
            (RedundantPellSelection.scores k A
              (RedundantPellSelection.selected k A)))))
      ⟨none, default,
        PaidFractionAdditionSignPipeline.scoreDifferenceOutputState k A i
          (RedundantPellSelection.selected k A)⟩
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2))

theorem selected_pair_sign_full_contract {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i : PellRationalSelection.Index k) :
    selectedPairSignFullContract b k A i := by
  exact ⟨candidate_pair_staged_sign_budget_bound hA i
      (RedundantPellSelection.selected k A),
    selected_pair_sign_spec k A i,
    selected_pair_sign_source_exec_bound k A hA i⟩

theorem candidate_pair_sign_contract {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    (squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) +
      squaredStagedBudget A
        (RedundantPellSelection.signed j.2
          (RedundantGridTable.certifiedTable k j.1)) +
      PaidFractionAdditionSignPipeline.combinedBudget
        (RedundantPellSelection.scores k A i)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j)) ≤
      2 * scoreStagedBudget b k +
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)) ∧
    (RedundantOrder.negativeData
        (RedundantPellSelection.difference k A i j).num.1
        (RedundantPellSelection.difference k A i j).num.2
        (RedundantPellSelection.difference k A i j).den.1
        (RedundantPellSelection.difference k A i j).den.2 =
      decide (PellRationalSelection.scores k
        (RedundantPellSelection.valuesMatrix A)
        (PellGridTable.certifiedTable k) i <
        PellRationalSelection.scores k
          (RedundantPellSelection.valuesMatrix A)
          (PellGridTable.certifiedTable k) j)) ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionSignPipeline.program
      (TM2.init
        (PaidFractionAdditionSignPipeline.Slot.full
          (PaidFractionAdditionFullPipeline.Slot.pipe (.product
            (PaidFractionAdditionProducts.Slot.work
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Slot.work Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw)))))
        (PaidFractionAdditionFullPipeline.inputOfFractions
          (RedundantPellSelection.scores k A i)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))))
      ⟨none, default, PaidFractionAdditionSignPipeline.scoreDifferenceOutputState k A i j⟩
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) := by
  exact ⟨candidate_pair_staged_sign_budget_bound hA i j,
    candidate_pair_sign_spec k A i j,
    candidate_pair_sign_source_exec_bound k A hA i j⟩

def scanPairStagedSignBudget (b k : ℕ) : ℕ :=
  (PellRationalSelection.indices k).length *
    (2 * scoreStagedBudget b k +
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2))

theorem scan_pair_staged_sign_budget_eq (b k : ℕ) :
    scanPairStagedSignBudget b k =
      2 * PellGateParameters.denominator k ^ 3 *
        (2 * scoreStagedBudget b k +
          ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
              8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
            1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)) := by
  simp [scanPairStagedSignBudget, PellRationalSelection.indices_length]

def candidatePairStagedSignCost (A : RedundantPellSelection.Qubit)
    {k : ℕ}
    (i j : PellRationalSelection.Index k) : ℕ :=
  squaredStagedBudget A
      (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1)) +
    squaredStagedBudget A
      (RedundantPellSelection.signed j.2
        (RedundantGridTable.certifiedTable k j.1)) +
    PaidFractionAdditionSignPipeline.combinedBudget
      (RedundantPellSelection.scores k A i)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (RedundantPellSelection.scores k A j))

def selectedScanPairRun (k : ℕ) (A : RedundantPellSelection.Qubit) :
    ℕ × PellRationalSelection.Index k :=
  scanFoldCost (RedundantPellSelection.scores k A)
    (candidatePairStagedSignCost A) (PellRationalSelection.initial k)
    (PellRationalSelection.indices k)

theorem candidate_pair_staged_sign_budget_bound_def {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (i j : PellRationalSelection.Index k) :
    candidatePairStagedSignCost A i j ≤
      2 * scoreStagedBudget b k +
        ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
            8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
          1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2) := by
  simpa [candidatePairStagedSignCost] using
    candidate_pair_staged_sign_budget_bound hA i j

theorem candidate_pair_staged_sign_cost_sum_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (j : PellRationalSelection.Index k) :
    ((PellRationalSelection.indices k).map (fun i =>
      candidatePairStagedSignCost A i j)).sum ≤
      scanPairStagedSignBudget b k := by
  let f : PellRationalSelection.Index k → ℕ := fun i =>
    candidatePairStagedSignCost A i j
  let C := 2 * scoreStagedBudget b k +
    ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
        8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
      1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)
  have hsum : ∀ xs : List (PellRationalSelection.Index k),
      (∀ i ∈ xs, f i ≤ C) → (xs.map f).sum ≤ xs.length * C := by
    intro xs
    induction xs with
    | nil => intro; simp
    | cons i xs ih =>
      intro hbound
      have hi := hbound i (by simp)
      have ht := ih (fun t ht => hbound t (by simp [ht]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hall : ∀ i ∈ PellRationalSelection.indices k, f i ≤ C := by
    intro i hi
    simpa [f, C] using candidate_pair_staged_sign_budget_bound_def k A hA i j
  simpa [f, C, scanPairStagedSignBudget] using
    hsum (PellRationalSelection.indices k) hall

theorem selected_pair_staged_sign_cost_sum_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A) :
    ((PellRationalSelection.indices k).map (fun i =>
      candidatePairStagedSignCost A i (RedundantPellSelection.selected k A))).sum ≤
      scanPairStagedSignBudget b k :=
  candidate_pair_staged_sign_cost_sum_bound k A hA (RedundantPellSelection.selected k A)

theorem selected_scan_pair_run_state (k : ℕ)
    (A : RedundantPellSelection.Qubit) :
    (selectedScanPairRun k A).2 = RedundantPellSelection.selected k A := by
  rw [selectedScanPairRun, scanFoldCost_snd,
    RedundantPellSelection.selected_scanFold]

theorem selected_scan_pair_run_cost_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A) :
    (selectedScanPairRun k A).1 ≤ scanPairStagedSignBudget b k := by
  let C := 2 * scoreStagedBudget b k +
    ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
        8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
      1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)
  have hcost : ∀ i j : PellRationalSelection.Index k,
      candidatePairStagedSignCost A i j ≤ C := by
    intro i j
    simpa [C] using candidate_pair_staged_sign_budget_bound_def k A hA i j
  have h := scanFoldCost_fst_le
    (RedundantPellSelection.scores k A)
    (candidatePairStagedSignCost A)
    (PellRationalSelection.initial k)
    (PellRationalSelection.indices k) C hcost
  simpa [selectedScanPairRun, C, scanPairStagedSignBudget] using h

theorem selected_scan_pair_trace_cost_bound {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A) :
    ((scanFoldTrace (RedundantPellSelection.scores k A)
        (PellRationalSelection.initial k) (PellRationalSelection.indices k)).map
      (fun p => candidatePairStagedSignCost A p.1 p.2)).sum ≤
      scanPairStagedSignBudget b k := by
  let C := 2 * scoreStagedBudget b k +
    ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
        8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
      1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 2)
  have hcost : ∀ i j : PellRationalSelection.Index k,
      candidatePairStagedSignCost A i j ≤ C := by
    intro i j
    simpa [C] using candidate_pair_staged_sign_budget_bound_def k A hA i j
  have h := scanFoldTrace_cost_sum_le
    (RedundantPellSelection.scores k A)
    (candidatePairStagedSignCost A)
    (PellRationalSelection.initial k)
    (PellRationalSelection.indices k) C hcost
  simpa [C, scanPairStagedSignBudget] using h

theorem selected_scan_pair_run_contract {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A) :
    (selectedScanPairRun k A).2 = RedundantPellSelection.selected k A ∧
      (selectedScanPairRun k A).1 ≤ scanPairStagedSignBudget b k := by
  exact ⟨selected_scan_pair_run_state k A,
    selected_scan_pair_run_cost_bound k A hA⟩

theorem selected_pair_scan_full_contract {b : ℕ} (k : ℕ)
    (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A) :
    (∀ i : PellRationalSelection.Index k,
      selectedPairSignFullContract b k A i) ∧
    ((PellRationalSelection.indices k).map (fun i =>
      candidatePairStagedSignCost A i (RedundantPellSelection.selected k A))).sum ≤
      scanPairStagedSignBudget b k := by
  exact ⟨fun i => selected_pair_sign_full_contract k A hA i,
    selected_pair_staged_sign_cost_sum_bound k A hA⟩

def candidateSquaredOutputLength (A : RedundantPellSelection.Qubit)
    {k : ℕ}
    (i : PellRationalSelection.Index k) : ℕ :=
  (PaidFractionAdditionFullPipeline.outputOfFractions
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) 0 0)
      (RedundantPellSelection.entry A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) 0 1))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
      (RedundantPellSelection.entry A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) 1 0)
      (RedundantPellSelection.entry A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)) 1 1)) (.emit .output)).length

def scanScoreOutputLengthBudget (b k : ℕ) : ℕ :=
  (PellRationalSelection.indices k).length *
    (128 * b + 128 * RedundantGridTable.gridPolynomial
      (PellGateParameters.denominator k) + 444)

theorem scan_score_output_length_budget_eq (b k : ℕ) :
    scanScoreOutputLengthBudget b k =
      2 * PellGateParameters.denominator k ^ 3 *
        (128 * b + 128 * RedundantGridTable.gridPolynomial
          (PellGateParameters.denominator k) + 444) := by
  simp [scanScoreOutputLengthBudget, PellRationalSelection.indices_length]

theorem candidate_squared_output_length_sum_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) :
    ((PellRationalSelection.indices k).map (candidateSquaredOutputLength A)).sum ≤
      scanScoreOutputLengthBudget b k := by
  let f : PellRationalSelection.Index k → ℕ := candidateSquaredOutputLength A
  let L := 128 * b + 128 * RedundantGridTable.gridPolynomial
    (PellGateParameters.denominator k) + 444
  have hsum : ∀ xs : List (PellRationalSelection.Index k),
      (∀ i ∈ xs, f i ≤ L) → (xs.map f).sum ≤ xs.length * L := by
    intro xs
    induction xs with
    | nil => intro; simp
    | cons i xs ih =>
      intro hbound
      have hi := hbound i (by simp)
      have ht := ih (fun j hj => hbound j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hall : ∀ i ∈ PellRationalSelection.indices k, f i ≤ L := by
    intro i hi
    simpa [f, L, candidateSquaredOutputLength] using candidate_squared_output_length_bound hA i
  simpa [f, scanScoreOutputLengthBudget, L] using
    hsum (PellRationalSelection.indices k) hall

def scanStagedBudget (b k : ℕ) : ℕ :=
  (PellRationalSelection.indices k).length * scoreStagedBudget b k

theorem scan_staged_budget_eq (b k : ℕ) :
    scanStagedBudget b k =
      2 * PellGateParameters.denominator k ^ 3 * scoreStagedBudget b k := by
  simp [scanStagedBudget, PellRationalSelection.indices_length]

theorem candidate_staged_budget_sum_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) :
    ((PellRationalSelection.indices k).map (fun i =>
      squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)))).sum ≤
      scanStagedBudget b k := by
  let f : PellRationalSelection.Index k → ℕ := fun i =>
    squaredStagedBudget A
      (RedundantPellSelection.signed i.2
        (RedundantGridTable.certifiedTable k i.1))
  have hsum : ∀ xs : List (PellRationalSelection.Index k),
      (∀ i ∈ xs, f i ≤ scoreStagedBudget b k) →
        (xs.map f).sum ≤ xs.length * scoreStagedBudget b k := by
    intro xs
    induction xs with
    | nil => intro; simp
    | cons i xs ih =>
      intro hbound
      have hi := hbound i (by simp)
      have ht := ih (fun j hj => hbound j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hall : ∀ i ∈ PellRationalSelection.indices k,
      f i ≤ scoreStagedBudget b k := by
    intro i hi
    simpa [f] using candidate_squared_staged_budget_bound hA i
  simpa [f, scanStagedBudget] using hsum (PellRationalSelection.indices k) hall

def scanStagedComparisonBudget (b k coef : ℕ) : ℕ :=
  scanStagedBudget b k + RedundantPellSelection.scanComparisonBudget b k coef

theorem scan_staged_comparison_budget_eq (b k coef : ℕ) :
    scanStagedComparisonBudget b k coef =
      2 * PellGateParameters.denominator k ^ 3 *
        (scoreStagedBudget b k +
          coef * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2) := by
  rw [scanStagedComparisonBudget, scan_staged_budget_eq,
    RedundantPellSelection.scan_comparison_budget_eq]
  simp only [PellRationalSelection.indices_length]
  ring

theorem candidate_staged_comparison_budget_sum_bound
    {b k : ℕ} {A : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A) (coef : ℕ) :
    ((PellRationalSelection.indices k).map (fun i =>
      squaredStagedBudget A
        (RedundantPellSelection.signed i.2
          (RedundantGridTable.certifiedTable k i.1)))).sum +
        RedundantPellSelection.scanComparisonBudget b k coef ≤
      scanStagedComparisonBudget b k coef := by
  have h := candidate_staged_budget_sum_bound (k := k) hA
  dsimp [scanStagedComparisonBudget]
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionChain

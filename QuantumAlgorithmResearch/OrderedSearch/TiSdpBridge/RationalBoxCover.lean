/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge

structure Box (ι : Type*) where
  lower : ι → ℚ
  upper : ι → ℚ

def Box.Contains {ι : Type*} (b : Box ι) (x : ι → ℝ) : Prop :=
  ∀ i, (b.lower i : ℝ) ≤ x i ∧ x i ≤ (b.upper i : ℝ)

variable {ι ω : Type*} [DecidableEq ι]

def Box.left (b : Box ι) (i : ι) (cut : ℚ) : Box ι :=
  ⟨b.lower, Function.update b.upper i cut⟩

def Box.right (b : Box ι) (i : ι) (cut : ℚ) : Box ι :=
  ⟨Function.update b.lower i cut, b.upper⟩

/-- Every point in a box lies in at least one of its two coordinate-cut subboxes. -/
theorem contains_left_or_right (b : Box ι) (x : ι → ℝ)
    (hx : b.Contains x) (i : ι) (cut : ℚ) :
    (b.left i cut).Contains x ∨ (b.right i cut).Contains x := by
  by_cases h : x i ≤ (cut : ℝ)
  · left
    intro j
    by_cases hji : j = i
    · subst j
      simpa [Box.left] using And.intro (hx i).1 h
    · simpa [Box.left, Function.update, hji] using hx j
  · right
    intro j
    by_cases hji : j = i
    · subst j
      simpa [Box.right] using And.intro (le_of_lt (lt_of_not_ge h)) (hx i).2
    · simpa [Box.right, Function.update, hji] using hx j

inductive Certificate (ι ω : Type*) where
  | unresolved : Certificate ι ω
  | leaf : ω → Certificate ι ω
  | split : ι → ℚ → Certificate ι ω → Certificate ι ω → Certificate ι ω

def check (reject : Box ι → ω → Bool) (b : Box ι)
    (c : Certificate ι ω) : Bool :=
  match c with
  | .unresolved => false
  | .leaf w => reject b w
  | .split i cut l r =>
      decide (b.lower i ≤ cut ∧ cut ≤ b.upper i) &&
        check reject (b.left i cut) l && check reject (b.right i cut) r
termination_by structural c

/-- A checked recursive box certificate excludes every feasible object whose coordinates lie in
the box, provided local rejection is sound. -/
theorem check_sound {α : Type*} (coordinates : α → ι → ℝ)
    (feasible : α → Prop) (reject : Box ι → ω → Bool)
    (local_sound : ∀ b w a, reject b w = true →
      b.Contains (coordinates a) → ¬ feasible a)
    (c : Certificate ι ω) (b : Box ι) (hcheck : check reject b c = true)
    (a : α) (ha : b.Contains (coordinates a)) : ¬ feasible a := by
  induction c generalizing b with
  | unresolved => simp [check] at hcheck
  | leaf w => exact local_sound b w a hcheck ha
  | split i cut l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨_, hl⟩, hr⟩
    rcases contains_left_or_right b (coordinates a) ha i cut with hleft | hright
    · exact ihl (b.left i cut) hl hleft
    · exact ihr (b.right i cut) hr hright

/-- A point between rational endpoints is within half their width of their midpoint. -/
theorem midpoint_bound (lower upper : ℚ) (x : ℝ)
    (hl : (lower : ℝ) ≤ x) (hu : x ≤ (upper : ℝ)) :
    |x - (((lower + upper) / 2 : ℚ) : ℝ)| ≤
      (((upper - lower) / 2 : ℚ) : ℝ) := by
  push_cast
  rw [abs_le]
  constructor <;> linarith

end QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge

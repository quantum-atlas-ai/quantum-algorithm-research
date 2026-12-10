module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedData

/-! # External selected-event semantics for the retained erased bit adder

Derivations live in Prop; the numerical program does not construct traces or
cost counters. Full-adder, list and Nat case operations are abstract sites,
not a machine simulation. Pair allocation, fuel representation and callers'
length/max/conversion costs are outside this deliberately local semantics.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.ErasedAddSemantics
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

inductive Event where
  | branch | head | tail | fullAdder | cons
  deriving DecidableEq, Repr

/-- Source-order events, with a completed child before the returned cons. -/
def trace : ℕ → List Event
  | 0 => [.branch,.cons]
  | n+1 => [.branch,.head,.head,.fullAdder,.tail,.tail] ++ trace n ++ [.cons]

/-- A value and trace of the actual recursive equations, not an input certificate. -/
inductive Evaluates : ℕ → List Bool → List Bool → Bool → List Bool → List Event → Prop where
  | zero (xs ys : List Bool) (c : Bool) : Evaluates 0 xs ys c [c] [.branch,.cons]
  | succ {n : ℕ} {xs ys : List Bool} {c : Bool} {out : List Bool} {t : List Event}
      (child : Evaluates n xs.tail ys.tail
        (binomialFullAdder (xs.headD false) (ys.headD false) c).2 out t) :
      Evaluates (n+1) xs ys c
        ((binomialFullAdder (xs.headD false) (ys.headD false) c).1 :: out)
        ([.branch,.head,.head,.fullAdder,.tail,.tail] ++ t ++ [.cons])

/-- The actual width-controlled adder always has a selected-event derivation. -/
theorem evaluates (n : ℕ) (xs ys : List Bool) (c : Bool) :
    Evaluates n xs ys c (BinomialErased.add n xs ys c) (trace n) := by
  induction n generalizing xs ys c with
  | zero => exact Evaluates.zero xs ys c
  | succ n ih => exact Evaluates.succ (ih xs.tail ys.tail _)

/-- Every derivation returns the value of the erased adder. -/
theorem value_eq {n : ℕ} {xs ys : List Bool} {c : Bool} {out : List Bool} {t : List Event}
    (h : Evaluates n xs ys c out t) : out = BinomialErased.add n xs ys c := by
  induction h with
  | zero => rfl
  | succ _ ih => simp only [BinomialErased.add,ih]

/-- Every derivation follows the canonical selected-event trace. -/
theorem trace_eq {n : ℕ} {xs ys : List Bool} {c : Bool} {out : List Bool} {t : List Event}
    (h : Evaluates n xs ys c out t) : t = trace n := by
  induction h with
  | zero => rfl
  | succ _ ih => simp only [trace,ih]

/-- Every possible derivation has exactly the same output and selected trace. -/
theorem deterministic {n : ℕ} {xs ys : List Bool} {c : Bool}
    {out₁ out₂ : List Bool} {t₁ t₂ : List Event}
    (h₁ : Evaluates n xs ys c out₁ t₁) (h₂ : Evaluates n xs ys c out₂ t₂) :
    out₁ = out₂ ∧ t₁ = t₂ :=
  ⟨(value_eq h₁).trans (value_eq h₂).symm,(trace_eq h₁).trans (trace_eq h₂).symm⟩

def price (b h t f c : ℕ) : Event → ℕ
  | .branch => b | .head => h | .tail => t | .fullAdder => f | .cons => c

/-- Arbitrary tariffs on five explicit source sites, with no runtime accounting. -/
theorem trace_price (n b h t f c : ℕ) :
    ((trace n).map (price b h t f c)).sum =
      (n+1)*(b+c)+n*(2*h+2*t+f) := by
  induction n with
  | zero => simp [trace,price]
  | succ n ih =>
    simp only [trace,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,price,ih]
    ring

/-- Arbitrary site tariffs determine the exact charge of any derivation. -/
theorem cost_eq {n : ℕ} {xs ys : List Bool} {carry : Bool}
    {out : List Bool} {events : List Event}
    (h : Evaluates n xs ys carry out events) (b hr tr fa co : ℕ) :
    (events.map (price b hr tr fa co)).sum =
      (n+1)*(b+co)+n*(2*hr+2*tr+fa) := by
  rw [trace_eq h]
  exact trace_price n b hr tr fa co

/-- The returned list contains all width positions and the final carry. -/
theorem output_length {n : ℕ} {xs ys : List Bool} {c : Bool}
    {out : List Bool} {events : List Event} (h : Evaluates n xs ys c out events) :
    out.length = n+1 := by
  induction h with
  | zero => rfl
  | succ _ ih => simp only [List.length_cons,ih]

/-- The canonical trace has exactly seven events per step and two base events. -/
theorem trace_length (n : ℕ) : (trace n).length = 7*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trace,List.length_append,List.length_cons,List.length_nil,ih]; omega

/-- Totality and exact selected costs follow for every width and input list. -/
theorem add_spec (n : ℕ) (xs ys : List Bool) (carry : Bool) :
    Evaluates n xs ys carry (BinomialErased.add n xs ys carry) (trace n) ∧
    (BinomialErased.add n xs ys carry).length = n+1 ∧
    (trace n).length = 7*n+2 :=
  ⟨evaluates n xs ys carry,output_length (evaluates n xs ys carry),trace_length n⟩

end QuantumAlgorithmResearch.MultivarNorm.ErasedAddSemantics

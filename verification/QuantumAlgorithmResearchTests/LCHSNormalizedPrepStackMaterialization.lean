module

import QuantumAlgorithmResearch.Concepts.BitWordCompiler.StackMaterializationCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! # Selected-bank materialization at the actual stack run clock -/

set_option autoImplicit false

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open QuantumAlgorithmResearch.LCHSNormalizedPreparation

/-- A single selected bank of a two-bank machine pays for its entire final
word, even when the other bank starts with arbitrary data. -/
example {Λ σ : Type}
    (M : Λ → TM2.Stmt (fun _ : Fin 2 => Bool) Λ σ) (bank : Fin 2)
    (ticks : ℕ) (first last : TM2.Cfg (fun _ : Fin 2 => Bool) Λ σ)
    (run : stackRun M ticks first = some last)
    (empty : first.stk bank = []) :
    (last.stk bank).length * ((last.stk bank).length + 2) ≤ stackRunClock M ticks first := by
  have emptyCharged : ∀ k ∈ ({bank} : Finset (Fin 2)), first.stk k = [] := by
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    exact empty
  simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.mul_one, Nat.one_mul] using
    stackRunClock_materialization M {bank} ticks first last run emptyCharged

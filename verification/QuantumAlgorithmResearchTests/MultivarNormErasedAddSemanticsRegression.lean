import QuantumAlgorithmResearch.MultivarNorm.ErasedAddSemantics

/-! # Strict consumers of external erased-add semantics -/
namespace Tests.MultivarNormErasedAddSemantics
open QuantumAlgorithmResearch.MultivarNorm
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open ErasedAddSemantics

/-- Totality is proved, not required as an input certificate. -/
example (n : ℕ) (xs ys : List Bool) (carry : Bool) :
    Evaluates n xs ys carry (BinomialErased.add n xs ys carry) (trace n) ∧
    (BinomialErased.add n xs ys carry).length = n+1 ∧
    (trace n).length = 7*n+2 := add_spec n xs ys carry

example {n : ℕ} {xs ys : List Bool} {carry : Bool}
    {out : List Bool} {events : List Event}
    (h : Evaluates n xs ys carry out events) (b hr tr fa co : ℕ) :
    out = BinomialErased.add n xs ys carry ∧ events = trace n ∧
    (events.map (price b hr tr fa co)).sum = (n+1)*(b+co)+n*(2*hr+2*tr+fa) :=
  ⟨value_eq h,trace_eq h,cost_eq h b hr tr fa co⟩

example {n : ℕ} {xs ys : List Bool} {carry : Bool}
    {x y : List Bool} {s t : List Event}
    (hx : Evaluates n xs ys carry x s) (hy : Evaluates n xs ys carry y t) :
    x = y ∧ s = t := deterministic hx hy

/-- Width zero ignores the lists but retains the actual carry bit. -/
example : BinomialErased.add 0 [true,true] [true] true = [true] ∧
    trace 0 = [.branch,.cons] := by decide +kernel

/-- The extra carry cell is real; the returned width is n+1, not n. -/
example : BinomialErased.add 1 [true] [true] false = [false,true] ∧
    (trace 1).length = 9 := by decide +kernel

/-- An oversized input is not silently claimed to be added without truncation. -/
example : BinomialErased.add 1 [true,true] [] false = [true,false] := by decide +kernel

/-- Stored zeros and absent input bits still cause all width-controlled steps. -/
example : BinomialErased.add 3 [false,false,false] [] false = [false,false,false,false] ∧
    (trace 3).length = 23 ∧
    ((trace 3).map (price 1 0 0 0 0)).sum = 4 ∧
    ((trace 3).map (price 0 1 0 0 0)).sum = 6 ∧
    ((trace 3).map (price 0 0 1 0 0)).sum = 6 ∧
    ((trace 3).map (price 0 0 0 1 0)).sum = 3 ∧
    ((trace 3).map (price 0 0 0 0 1)).sum = 4 ∧
    ((trace 3).map (price 2 3 5 7 11)).sum = 121 := by decide +kernel

example (n : ℕ) (xs ys : List Bool) (carry : Bool) :
    ∃ events, Evaluates n xs ys carry (BinomialErased.add n xs ys carry) events :=
  ⟨trace n,evaluates n xs ys carry⟩

#print axioms ErasedAddSemantics.evaluates
#print axioms ErasedAddSemantics.deterministic
#print axioms ErasedAddSemantics.cost_eq
#print axioms ErasedAddSemantics.add_spec

end Tests.MultivarNormErasedAddSemantics

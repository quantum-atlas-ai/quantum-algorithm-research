module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Local indexed-array driver transitions. A logical aggregate handle has
`k+1` bits in this declared local model. This is not a claim that arbitrary
flat global addresses fit in that width. Global handle routing and allocation
remain separate obligations of the enclosing execution.

Fees are instrumentation, excluded from production execution and host timing.
Call fees cover call/return, scalar metadata copying and the stated number of
aggregate-handle transfers, without deep aggregate copies. Map fees cover only
headers, length, indices and traversal. Callback work and scalar deep copies
must be charged separately at the actual enclosing call sites. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

/-- Exact local call fee; `refs` counts logical aggregate-handle transfers. -/
def gaussianDriverCallCharge (k refs : ℕ) (args : List ℕ) : ℕ :=
  16 * (16 + refs * (k + 1) + (args.map (fun a => a.size + 1)).sum)

/-- Return the supplied value through a charged local call/return transition.
Evaluating the argument `value` is not paid by this wrapper. -/
def gaussianDriverCall {α : Type} (k refs : Nat) (args : List Nat) (value : α) :
    GaussianScanResult α :=
  ⟨value, gaussianDriverCallCharge k refs args⟩

/-- Exact traversal-only fee, independent of callback and element payloads. -/
def gaussianDriverMapCharge (k m : ℕ) : ℕ :=
  16 * (m.size + k + 16) + ∑ j : Fin m, 16 * (j.val.size + k + 4)

/-- Execute `xs.map f`: one callback per entry of the actual source vector.
No callback cost oracle is accepted and no callback-internal cost is certified. -/
def gaussianDriverMap {α β : Type} (k : Nat) {m : Nat} (xs : Vector α m)
    (f : α → β) : GaussianScanResult (Vector β m) :=
  ⟨xs.map f, gaussianDriverMapCharge k m⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

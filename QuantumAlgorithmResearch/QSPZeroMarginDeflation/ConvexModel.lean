module

public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-! # Finite rational inputs and coefficient-derived single-root profiles

The acceptance test and locator use only finite rational arithmetic.  The
profile coefficients are actually computed from input coefficients, not selected
from an unknown spectral factor.  No FFT or bit-time theorem is implicit here.
-/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Exact finite rational input test, not a tolerance-based root certificate. -/
def convexAccept {n : ℕ} (p : Fin (n + 2) → ℚ) : Bool :=
  decide ((∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < p 0 ∧ 0 < p 1)

/-- A genuine total program: reject invalid data or return the rational root one. -/
def convexRootLocator {n : ℕ} (p : Fin (n + 2) → ℚ) : Option ℚ :=
  if convexAccept p then some 1 else none

/-- Literal nonnegative Laurent coefficients of the deflated profile. -/
def convexProfileCoefficients {n : ℕ} (p : Fin (n + 2) → ℚ) : Fin (n + 1) → ℚ :=
  fun l => ∑ i, ∑ j, if i.val < j.val then
    p i * p j * ((j.val - i.val - l.val : ℕ) : ℚ) else 0

noncomputable section

/-- The input polynomial, with no certificate fields or chosen complement. -/
def convexInput {n : ℕ} (p : Fin (n + 2) → ℚ) : Polynomial ℂ :=
  ∑ i, C (p i : ℂ) * X ^ i.val

/-- Weighted squared geometric sums; this is a specification of the computed profile. -/
def convexProfile {n : ℕ} (p : Fin (n + 2) → ℚ) (z : ℂ) : ℝ :=
  ∑ i, ∑ j, if i.val < j.val then
    (p i : ℝ) * (p j : ℝ) * ‖∑ k ∈ Finset.range (j.val - i.val), z ^ k‖ ^ 2 else 0

/-- A rationally computed circle upper bound, including the exact value at one. -/
def convexBudget {n : ℕ} (p : Fin (n + 2) → ℚ) : ℚ :=
  ∑ i, ∑ j, if i.val < j.val then
    p i * p j * ((j.val - i.val : ℕ) : ℚ) ^ 2 else 0

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation

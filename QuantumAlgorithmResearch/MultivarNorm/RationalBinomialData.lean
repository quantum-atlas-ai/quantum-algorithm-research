module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticData
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Sqrt
/-! # Executable rational certificates with relative normalization slack

Only integer square root and rational arithmetic are used in the generator.
The subsequent numerical circuit gates are still ideal, not a finite gate set.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Exact sharp norm of a rational-real binomial on the fixed joint domain. -/
def rationalBinomialNorm (d z : ℚ) : ℚ := |d| + |z| / 2

/-- Relative slack affects normalization, not the polynomial coefficients. -/
def rationalBinomialScale (d z τ : ℚ) : ℚ := (1 + τ) * rationalBinomialNorm d z

/-- The grid is finite and depends on relative slack, not coefficient magnitude. -/
def rationalBinomialGrid (τ : ℚ) : ℕ := ⌈4 * (1 + τ) / τ⌉₊ + 1

/-- A rational lower approximation to a square root; this definition executes. -/
def rationalBinomialSqrtDown (q : ℚ) (N : ℕ) : ℚ :=
  (Nat.sqrt ⌊q * (N : ℚ)^2⌋₊ : ℚ) / N

/-- The amplitude is rounded inside a provably wide enough certificate interval. -/
def rationalBinomialAmplitude (d z τ : ℚ) : ℚ :=
  rationalBinomialSqrtDown (1 - |d| / rationalBinomialScale d z τ) (rationalBinomialGrid τ)

/-- Correct the other coefficient exactly, rather than round the target polynomial. -/
def rationalBinomialInternal (d z τ : ℚ) : ℚ :=
  z / (2 * rationalBinomialScale d z τ * rationalBinomialAmplitude d z τ ^ 2)

/-- A diagnostic executable guard; its acceptance is proved, not assumed. -/
def rationalBinomialCheck (d z τ : ℚ) : Bool :=
  let β := rationalBinomialScale d z τ
  let t := rationalBinomialAmplitude d z τ
  let u := rationalBinomialInternal d z τ
  decide (0 < β ∧ 0 ≤ t ∧ |u| ≤ 1 ∧ t^2 + |d/β| ≤ 1 ∧ 2*t^2*u = z/β)

noncomputable def rationalBinomialWord {S : Type} [Fintype S] [DecidableEq S]
    (d z τ : ℚ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  reenteredQuadraticWord (S := S) (rationalBinomialAmplitude d z τ : ℝ)
    (rationalBinomialInternal d z τ : ℂ) D P

end QuantumAlgorithmResearch.MultivarNorm

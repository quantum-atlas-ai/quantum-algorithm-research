module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! # Finite-window data for joint multivariable polynomial synthesis

A window has `n` real entries indexed by `0, …, n-1`; `v n = 0` is the
right zero extension. These definitions describe a window scheme, not all
legal quantum query circuits. The source convention is `n = Q + 1`.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Squared norm of the entries of a finite real window. -/
def windowNormSq (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, v i ^ 2

/-- One-step autocorrelation, with the last term zero when `v n = 0`. -/
def windowCorrelation (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, v i * v (i + 1)

/-- Left boundary plus all difference energies, including the right boundary. -/
def windowEnergy (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  v 0 ^ 2 + ∑ i ∈ Finset.range n, (v (i + 1) - v i) ^ 2

end QuantumAlgorithmResearch.MultivarNorm

module

public import Mathlib.Data.Real.Sqrt
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs

@[expose] public section

/-!
# Scalar finite-error multiplicity model

This is the scalar model from the system-only CP/TNI reduction in
`multiplicity-spectator.tex`.
It includes the perpendicular high-space mass, permits signed coherence,
and does not assume equal endpoint success probabilities.

A theorem about this scalar model alone is not the arbitrary-channel
multiplicity theorem: superoperator twirling, the covariant Choi cone,
the actual matrix trace norm, and Kraus transport remain separate bridges.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- The positive target-weight normalization when `C ≥ 1` and `w ∈ [0,1]`. -/
def Q (C w : ℝ) : ℝ := 1 + (C - 1) * w

/-- Low-coordinate error numerator, before dividing by `Q`. -/
def L (m : ℕ) (C e b w : ℝ) : ℝ :=
  (C - 1) * w * (1 - w) - (m : ℝ) * e * w + b * (1 - w)

/-- Total perpendicular high-space mass, not a single omitted eigenvalue. -/
def R (m : ℕ) (e n w : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (e * w + n * (1 - w))


/-- Conditional system-only scalar error, including the full high block. -/
def err (m : ℕ) (C e b n c w : ℝ) : ℝ :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator (L m C e b w) (R m e n w)
    ((c - Q C w) ^ 2 * w * (1 - w)) / Q C w

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

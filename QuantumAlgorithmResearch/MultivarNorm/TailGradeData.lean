module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Span.Basic
/-! # Tail spaces of the full polynomial response

These spaces are defined from response coefficients, before any unknown
operator tuple is supplied. Truncation is required for the response itself.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coefficient span of words of length at least s. -/
noncomputable def responseTail (H : List J → E) (s : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ {x | ∃ w : List J, s ≤ w.length ∧ H w = x}

/-- The orthogonal grade between successive nested tail spaces. -/
noncomputable def responseGrade (H : List J → E) (s : ℕ) : Submodule ℂ E :=
  responseTail H s ⊓ (responseTail H (s + 1))ᗮ

end QuantumAlgorithmResearch.MultivarNorm

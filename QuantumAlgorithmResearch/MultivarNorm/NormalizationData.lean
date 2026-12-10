module

public import Mathlib.Analysis.Normed.Module.Basic
/-! # Normalized-target error data

These quantities isolate the error caused by replacing the ideal normalization
ratio `a = β/B` by one. They do not assert the existence of a compiler.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Relative selected-block error of a realization with ratio `a = β/B`. -/
noncomputable def normalizationDefect (a : ℝ) : ℝ := 1 - a⁻¹

end QuantumAlgorithmResearch.MultivarNorm

module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData
/-! # Rational mixed-word witnesses on the original quadratic joint domain

Changing only the second diagonal sign exchanges the constructive interference
between xy + yx and xy - yx. The original specified block and raw frames stay fixed.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- A noncommuting two-dimensional family with a sign-sensitive mixed word. -/
noncomputable def quadraticMixedTuple (neg : Bool) : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => !![3/5, 0; 0, if neg then -9/10 else 9/10]
  | true => !![0, 2/5; 0, 0]

/-- The single nonzero entry of a weighted mixed polynomial on this family. -/
noncomputable def quadraticMixedAmplitude (neg : Bool) (lam mu : ℂ) : ℂ :=
  (6/25)*lam + (if neg then -9/25 else 9/25)*mu

end QuantumAlgorithmResearch.MultivarNorm

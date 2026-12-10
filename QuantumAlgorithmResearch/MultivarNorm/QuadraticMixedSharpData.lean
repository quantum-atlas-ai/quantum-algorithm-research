module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData
public import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Frozen data for the sharp mixed quadratic norm
The analytic source is the sharp mixed-norm analysis.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
noncomputable section

/-- The two-branch coefficient bound on the original weighted joint domain. -/
def quadraticMixedBound (lam mu : ℂ) : ℝ :=
  if ‖mu‖ ≤ 2 * ‖lam‖ then Real.sqrt (4 * ‖lam‖^2 + 3 * ‖mu‖^2) / 4
  else ‖mu‖ / 2

/-- Three-dimensional attainers for the two signs, in rationalized coordinates. -/
def quadraticMixedSharpTuple (neg : Bool) : Bool → Matrix (Fin 3) (Fin 3) ℂ
  | false => !![0, ((2 * Real.sqrt 7 / 7 : ℝ) : ℂ), 0;
               0, 0, 0; ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, 0]
  | true => !![0, 0, (if neg then -1 else 1) *
                   ((Real.sqrt 3 * Real.sqrt 7 / 14 : ℝ) : ℂ);
               1/2, 0, 0; 0, 0, 0]

end
end QuantumAlgorithmResearch.MultivarNorm

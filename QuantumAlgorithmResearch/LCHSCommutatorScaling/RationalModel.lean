import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalPreparedLCU
/-! # Finite rational data for the actual three-term preparation

The label space is the native `Option (Fin 2)` of the numerical preparation
backend. Rational coefficient data and their nonnegative weights are explicit;
this model does not assume a numerical block-encoding error bound.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Three executable nonnegative rational weights. -/
def rationalRescaledWeights (c h d : ℚ) : Option (Fin 2) → ℚ
  | none => |c|
  | some j => ![|h|, |d|] j

/-- The original signed coefficients, before their phases are put into SELECT. -/
noncomputable def rationalRescaledCoefficients (c h d : ℚ) : Option (Fin 2) → ℂ
  | none => (c : ℂ)
  | some j => ![Complex.I * (h : ℂ), (d : ℂ)] j

/-- Only identity and the two supplied involutions are selected. -/
def rationalRescaledUnitaries {I : Type} [DecidableEq I]
    (P Q : Matrix I I ℂ) : Option (Fin 2) → Matrix I I ℂ
  | none => 1
  | some j => ![P, Q] j

/-- Coefficient approximation is measured before normalization or numerical PREPARE. -/
noncomputable def rationalRescaledCoefficientError (a ω c s : ℝ) (c' h' d' : ℚ) : ℝ :=
  |(c' : ℝ) - c| + |(h' : ℝ) - ω * s| + |(d' : ℝ) - a * s|

end QuantumAlgorithmResearch.LCHSCommutatorScaling

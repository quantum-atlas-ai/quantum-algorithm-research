module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedProgram
public import Mathlib.Logic.Function.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Actual profile-only DC regularization

This executes one rational addition on the returned profile coefficients.
The input polynomial coefficients are never scaled. Positive regularization is
an approximation tool; it does not make the output an exact complement or unitary.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Add the rational floor once, to the actual zero-frequency output coefficient. -/
def regularizedConvexCoefficientsRun {n : ℕ}
    (p : Fin (n + 2) → ℚ) (η : ℚ) : RatRun (Fin (n + 1) → ℚ) :=
  ratBind (convexCoefficientsVectorRun p) fun c =>
    ratBind (ratAdd (c 0) η) fun a => ratReturn (Function.update c 0 a)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulusModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! An explicit genuinely saturated input family and its explicit real radial
witnesses. These are mathematical objects, not algorithm inputs or root oracles.
Only positive-degree theorems interpret the total division by d as a width. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Coefficients of (1 + X^d)/2, including the consistent constant d=0 case. -/
def gramSharpCoefficients (d : ℕ) (i : Fin (d + 1)) : ℂ :=
  (if i = 0 then 1 / 2 else 0) + (if i = Fin.last d then 1 / 2 else 0)

/-- Explicit positive solution to h²=4η(1+h), not a supplied unknown zero. -/
def gramSharpStep (η : ℝ) : ℝ := 2 * η + 2 * Real.sqrt (η + η ^ 2)

/-- Actual logarithmic location of the positive reciprocal profile zeros. -/
def gramSharpWidth (d : ℕ) (η : ℝ) : ℝ := Real.log (1 + gramSharpStep η) / d

def gramSharpRadius (d : ℕ) (η : ℝ) : ℝ := Real.exp (gramSharpWidth d η)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

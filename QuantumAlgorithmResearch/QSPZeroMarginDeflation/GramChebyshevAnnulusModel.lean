module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact real-part annuli for the existing finite Laurent profile. The
cosine polynomial is a proof object; no numerical producer or old grid changes. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Angular evenization of the same Hermitian Laurent data. -/
def gramChebyshevPolynomial {d : ℕ} (c : Fin (d+1) → ℂ) (z : ℂ) : Polynomial ℝ :=
  ∑ i : Fin (d+1), if i.val=0 then C (c i).re
    else C (2*(c i*z^i.val).re)*Chebyshev.T ℝ (i.val:ℤ)

/-- Exact maximal uniform OPEN half-width. Positive-degree results are guarded. -/
def gramChebyshevWidth (d : ℕ) (η : ℝ) : ℝ := 2*Real.arsinh (Real.sqrt η)/(d:ℝ)

def gramChebyshevDomain (d : ℕ) (η : ℝ) : Set ℂ :=
  {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < gramChebyshevWidth d η}

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

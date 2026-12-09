module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusOptimal
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Exact uniform strict-margin zero-floor annuli; all definitions are
mathematical comparison objects, never altered input to an FFT producer. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def gramStrictChebyshevWidth (d : ℕ) (δ : ℝ) : ℝ :=
  2*Real.arcosh ((1-δ)⁻¹)/(d:ℝ)

def gramStrictChebyshevDomain (d : ℕ) (δ : ℝ) : Set ℂ :=
  {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < gramStrictChebyshevWidth d δ}

def gramStrictChebyshevFamily (d : ℕ) (δ : ℝ) (i : Fin (d+1)) : ℂ :=
  ((1-δ:ℝ):ℂ)*gramSharpCoefficients d i

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

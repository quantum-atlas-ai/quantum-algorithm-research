module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! # Same-canonical-gauge true Laurent reference data

This is a mathematical observer of the original b/a Fourier coefficients,
not a finite-bit producer, solve algorithm, phase oracle or charged operation.
The supplied R is constrained by the existing complete strictRatioOuterSpec;
no new factor or gauge is selected by this observer.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The real coordinate vector is derived from the same true Laurent Fourier
reference, not supplied independently by a caller. Its complex identification
must be proved from the original input in the complete contracts. -/
def rhwCanonicalGaugeCoefficients (d : ℕ) (β : Fin (2*d+1) → ℂ)
    (R : Polynomial ℂ) : Fin (d+1) → ℝ :=
  fun j => (strictRatioLaurentFourier d β R (j.val:ℤ)).im

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

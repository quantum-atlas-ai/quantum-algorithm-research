module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Actual Gram product and its entire logarithmic coordinate. The coefficients
are the scalar values of the Cauchy series of that same function, at radius 1/d.
These are mathematical objects, not numerical oracles or an executable plan. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- The original polynomial's reciprocal-conjugate Gram product. Inversion at
zero is totalized; annulus estimates separately derive that their point is nonzero. -/
noncomputable def gramCauchyLaurent (P : Polynomial ℂ) (ζ : ℂ) : ℂ :=
  P.eval ζ * star (P.eval ((star ζ)⁻¹))

/-- Explicit polynomial/exponential coordinate, not a supplied analytic surrogate. -/
noncomputable def gramCauchyCoordinate (P : Polynomial ℂ) (z w : ℂ) : ℂ :=
  P.eval (z * Complex.exp w) *
    (P.map (starRingEnd ℂ)).eval (z⁻¹ * Complex.exp (-w))

/-- The actual Cauchy series, with center zero and degree-scale radius. Results
about this radius require d>0; no assertion about the d=0 coefficients is implicit. -/
noncomputable def gramCauchySeries (P : Polynomial ℂ) (d : ℕ) (z : ℂ) :=
  cauchyPowerSeries (gramCauchyCoordinate P z) 0 (1 / (d : ℝ))

/-- Scalar coefficient of the same Cauchy series, evaluated on n copies of 1. -/
noncomputable def gramCauchyCoefficient (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  gramCauchySeries P d z n (fun _ => 1)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers

/-! # Explicit zero-margin QSP research families

These definitions contain only input coefficients and explicit candidate factors.
They do not contain a residual or stability certificate as a data field.  The
quadratic family tests quantitative deflated-profile assumptions; the rationally
parametrised linear family tests exact-completion sensitivity, not phase recovery.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

/-- A degree-two convex-coefficient input, with fixed saturated circle point one. -/
def profileInput (a : ℝ) : Polynomial ℂ :=
  C (1 / 2 : ℂ) * (1 + C (a : ℂ) * X + C ((1 - a : ℝ) : ℂ) * X ^ 2)

/-- The coefficient-derived smooth profile after removing `‖z-1‖²`. -/
def profileValue (a : ℝ) (z : ℂ) : ℝ :=
  ((1 - a) * z.re + 1 - a ^ 2 / 2) / 2

/-- Rational parametrisation of a positive amplitude on the unit semicircle. -/
def sharpA (u : ℝ) : ℝ := (1 - u ^ 2) / (1 + u ^ 2)

/-- The complementary endpoint amplitude in the same rational parametrisation. -/
def sharpT (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2)

/-- Input distance to the zero-margin endpoint; no square-root operation is used. -/
def sharpDelta (u : ℝ) : ℝ := 1 - sharpA u

/-- The degree-one input family. Rational `u` gives rational coefficients. -/
def sharpInput (u : ℝ) : Polynomial ℂ :=
  C (((sharpA u / 2 : ℝ) : ℂ)) * (1 + X)

/-- An explicit positive-at-zero, open-disk-zero-free completion candidate. -/
def sharpFactor (u : ℝ) : Polynomial ℂ :=
  C ((((1 + sharpT u) / 2 : ℝ) : ℂ)) -
    C ((((1 - sharpT u) / 2 : ℝ) : ℂ)) * X

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

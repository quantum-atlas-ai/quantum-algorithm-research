module

public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Actual Cauchy coefficients and half-log series of a finite Laurent profile

The principal logarithm is applied to the supplied Laurent profile, not to its
unknown factor. The full half-series is an analysis object; the four-FFT program
never evaluates this infinite sum or reads a comparison factor.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def profileLogCoefficient {m : ℕ} (c : Fin (m + 1) → ℝ) (n : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z : ℂ in C(0, 1), z ^ (-((n + 1 : ℕ) : ℤ)) *
      Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z)

def profileLogSeries {m : ℕ} (c : Fin (m + 1) → ℝ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, profileLogCoefficient c n * z ^ n) - profileLogCoefficient c 0 / 2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

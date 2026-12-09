module

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatContact
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryFFT
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramStrictChebyshevUnit
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioModel

/-!
# QSP zero-margin deflation module consumer

Check boundary, FFT, Chebyshev, and finite-ratio interfaces from a client module.
-/

open QuantumAlgorithmResearch.QSPZeroMarginDeflation

#check boundary_cayley_rat_contact_soundness_certificate
#check gaussian_binary_fft_value
#check gram_strict_cheb_unit_margin

example (x : GaussianDyadicScalar) :
    strictFiniteRatioNegConj x = (-x.1, x.2) :=
  rfl

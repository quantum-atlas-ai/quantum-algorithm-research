module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileFFTModel

@[expose] public section

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Literal sample DFT and the actual two-transform half-spectrum execution

The DC half weight and the included Nyquist bin are explicit. These definitions
are generic in the supplied samples; linking them to a profile uses the actual
first-transform sampling theorem, not an unknown spectral factor.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

def sampleLogCoefficient (N : ℕ) (samples : Fin N → ℂ) (ω : ℂ) (n : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ l : Fin N, samples l * ω ^ (-(n * l.val : ℤ))

def discreteHalfSpectrum (N : ℕ) (samples : Fin N → ℂ) (ω : ℂ) (j : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * sampleLogCoefficient N samples ω 0 +
    ∑ l ∈ Finset.range (N / 2 + 1),
      if l = 0 then 0 else sampleLogCoefficient N samples ω l * ω ^ (l * j)

def outerHalfSeries (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, a (n : ℤ) * z ^ n) - a 0 / 2

def sampleHalfProjectionRun (k : ℕ) (samples : Fin (2 ^ k) → ℂ) :
    (Fin (2 ^ k) → ℂ) × ℕ × ℕ :=
  let coeffRun := radixTwoNormalisedFourier k samples
  let projectRun := radixTwoPositiveFourier k
    (fun l => if l.val = 0 then (2 : ℂ)⁻¹ * coeffRun.1 l
      else if l.val ≤ 2 ^ k / 2 then coeffRun.1 l else 0)
  (projectRun.1, coeffRun.2.1 + projectRun.2.1 + 1,
    coeffRun.2.2 + projectRun.2.2)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

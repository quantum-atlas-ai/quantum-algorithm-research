module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Four-transform coefficient producer for literal Laurent profiles

The first transform evaluates the actual finite profile; the next three compute
log coefficients, projected log samples and exponential coefficients. No exact
factor is an input. This is exact complex arithmetic with analytic log/exp
primitives, not a finite-bit implementation. Truncated output grid verification
would require a separate fifth transform and is not returned here.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Qatlib

/-- Positive-frequency bins include DC once; negative frequencies occupy the
high bins. The disjointness condition `2*n < 2^k` belongs to the correctness theorem. -/
def profileLaurentBins {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) : Fin (2 ^ k) → ℂ :=
  fun j => if j.val ≤ n then (c (Fin.ofNat (n + 1) j.val) : ℂ)
    else if 2 ^ k - n ≤ j.val then (c (Fin.ofNat (n + 1) (2 ^ k - j.val)) : ℂ)
    else 0

structure ProfileFourierRun (k : ℕ) where
  profileSamples : Fin (2 ^ k) → ℂ
  coefficients : Fin (2 ^ k) → ℂ
  multiplications : ℕ
  additions : ℕ
  logarithms : ℕ
  exponentials : ℕ

/-- The actual four FFT calls. Nyquist is retained by the half-spectrum projection. -/
def profileFourierRun {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) : ProfileFourierRun k :=
  let first := radixTwoPositiveFourier k (profileLaurentBins c k)
  let second := radixTwoNormalisedFourier k
    (fun j => ((Real.log (first.1 j).re : ℝ) : ℂ))
  let third := radixTwoPositiveFourier k
    (fun j => if j.val = 0 then (2 : ℂ)⁻¹ * second.1 j
      else if j.val ≤ 2 ^ k / 2 then second.1 j else 0)
  let fourth := radixTwoNormalisedFourier k (fun j => Complex.exp (third.1 j))
  ⟨first.1, fourth.1,
    first.2.1 + second.2.1 + third.2.1 + fourth.2.1 + 1,
    first.2.2 + second.2.2 + third.2.2 + fourth.2.2, 2 ^ k, 2 ^ k⟩

/-- The finite-degree output uses the same returned fourth-transform coefficients. -/
def profileFourierOutput {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) : Polynomial ℂ :=
  ∑ i : Fin (n + 1), C ((profileFourierRun c k).coefficients
    (Fin.ofNat (2 ^ k) i.val)) * X ^ i.val

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # A specified four-FFT floor producer for arbitrary complex input

The first FFT evaluates the input polynomial from its literal coefficient
array.  The producer adds a floor to its squared-modulus defect, normalizes by
an explicit coefficient budget, computes the log half-spectrum and exponent,
and returns the same fourth-FFT coefficients with the budget scale restored.
The input polynomial itself is unchanged.  This exact-analytic model does not
claim a finite-bit backend, total machine time, or preservation of boundary
zeros.  No unknown factor, roots, tails or error certificate is an input.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Qatlib
open scoped BigOperators

/-- The input array fixes the original polynomial. -/
def generalFloorInput {d : ℕ} (p : Fin (d + 1) → ℂ) : Polynomial ℂ :=
  laurentCoefficientPolynomial p

/-- A finite, input-derived scale using real absolute values, not a supplied gap. -/
def generalFloorScale {d : ℕ} (p : Fin (d + 1) → ℂ) : ℝ :=
  2 + (∑ i, (|(p i).re| + |(p i).im|)) ^ 2

/-- The normalized Hermitian Laurent comparison profile is determined by p.
It is an analysis representation; the FFT producer samples the actual input. -/
def generalFloorProfile {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) : Fin (d + 1) → ℂ :=
  fun i => ((if i.val = 0 then (1 + η : ℂ) else 0) -
    genTrace (gramOuter p) (i.val : ℤ)) / (generalFloorScale p : ℂ)

/-- Pad the literal input into the same transform grid. Correctness requires
`d + 1 ≤ 2^k`; the total definition does not wrap a visited input index. -/
def generalFloorInputBins {d : ℕ} (p : Fin (d + 1) → ℂ) (k : ℕ) : Fin (2 ^ k) → ℂ :=
  fun j => if h : j.val < d + 1 then p ⟨j.val, h⟩ else 0

structure GeneralFloorRun (k : ℕ) where
  inputSamples : Fin (2 ^ k) → ℂ
  profileSamples : Fin (2 ^ k) → ℂ
  coefficients : Fin (2 ^ k) → ℂ
  multiplications : ℕ
  additions : ℕ
  logarithms : ℕ
  exponentials : ℕ

/-- Exactly four recursive transforms. The budget restoration scales the same
returned coefficients; counters here cover FFT butterflies/normalizations/DC
and that final N-wide complex scaling. Real defect/budget work is separate. -/
def generalFloorRun {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) (k : ℕ) :
    GeneralFloorRun k :=
  let M := generalFloorScale p
  let first := radixTwoPositiveFourier k (generalFloorInputBins p k)
  let profile := fun j => (((1 + η - Complex.normSq (first.1 j)) / M : ℝ) : ℂ)
  let second := radixTwoNormalisedFourier k
    (fun j => ((Real.log (profile j).re : ℝ) : ℂ))
  let third := radixTwoPositiveFourier k
    (fun j => if j.val = 0 then (2 : ℂ)⁻¹ * second.1 j
      else if j.val ≤ 2 ^ k / 2 then second.1 j else 0)
  let fourth := radixTwoNormalisedFourier k (fun j => Complex.exp (third.1 j))
  let scaled := fun j => ((Real.sqrt M : ℝ) : ℂ) * fourth.1 j
  ⟨first.1, profile, scaled,
    first.2.1 + second.2.1 + third.2.1 + fourth.2.1 + 1 + 2 ^ k,
    first.2.2 + second.2.2 + third.2.2 + fourth.2.2, 2 ^ k, 2 ^ k⟩

/-- The degree-truncated output uses this execution's scaled coefficients. -/
def generalFloorOutput {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) (k : ℕ) : Polynomial ℂ :=
  ∑ i : Fin (d + 1), C ((generalFloorRun p η k).coefficients
    (Fin.ofNat (2 ^ k) i.val)) * X ^ i.val

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

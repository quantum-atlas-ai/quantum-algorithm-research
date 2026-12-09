module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Actual contour coefficients and an executed half-spectrum/DFT output.
The infinite half-log series is used only as an analysis comparison object.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

def hermitianLogCoefficient {m : ℕ} (c : Fin (m + 1) → ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z : ℂ in C(0, 1), z ^ (-((n + 1 : ℕ) : ℤ)) *
      Complex.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval c z)

def hermitianLogSeries {m : ℕ} (c : Fin (m + 1) → ℂ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, hermitianLogCoefficient c n * z ^ n) - hermitianLogCoefficient c 0 / 2

/-- The actual three downstream transforms from the literal profile samples.
The input-polynomial FFT and final scale are accounted for by generalFloorRun. -/
def hermitianProfileFFT {m : ℕ} (c : Fin (m + 1) → ℂ) (k : ℕ) : Fin (2 ^ k) → ℂ :=
  let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let samples := fun j : Fin (2 ^ k) =>
    ((Real.log (Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval c (ω ^ j.val)).re : ℝ) : ℂ)
  let half := (sampleHalfProjectionRun k samples).1
  (radixTwoNormalisedFourier k (fun j => Complex.exp (half j))).1

def hermitianProfileFFTOutput {m : ℕ} (c : Fin (m + 1) → ℂ) (k : ℕ) : Polynomial ℂ :=
  ∑ i : Fin (m + 1), C (hermitianProfileFFT c k (Fin.ofNat (2 ^ k) i.val)) * X ^ i.val

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

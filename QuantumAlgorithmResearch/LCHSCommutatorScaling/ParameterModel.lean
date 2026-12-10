import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalModel
import QuantumAlgorithmResearch.DenseHistory.CertifiedPhase
import Mathlib.Data.Nat.Log
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-! Executable rational parameters for the anticommuting family.
The real frequency appears only in correctness statements, not in these definitions. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Binary precision selected entirely by rational arithmetic. -/
def rationalPrecisionBits (x : ℚ) : ℕ := Nat.clog 2 (Nat.ceil x)

/-- The square-root input lies in `(0,1)` when `0 < a < ω`. -/
def rationalFrequencyRatio (a ω : ℚ) : ℚ := 1 - (a / ω) ^ 2

/-- A positive computable lower bound for the true frequency. -/
def rationalFrequencyLower (a ω : ℚ) : ℚ := (ω ^ 2 - a ^ 2) / ω

/-- The upper endpoint stays positive even at zero precision. -/
def rationalFrequencyUpper (a ω : ℚ) (k : ℕ) : ℚ :=
  ω * (rationalSqrtBracket (rationalFrequencyRatio a ω) k).2.1

/-- Conservative computable radius used only for precision allocation. -/
def rationalFamilyRadius (a ω : ℚ) : ℚ :=
  1 + (|ω| + |a|) / rationalFrequencyLower a ω

/-- Sensitivity of the three coefficients to a frequency perturbation. -/
def rationalFrequencySensitivity (a ω t : ℚ) : ℚ :=
  let L := rationalFrequencyLower a ω
  |t| + (|ω| + |a|) * (|t| / L + 1 / L ^ 2)

/-- The actual bisection precision, from the requested final error. -/
def rationalCoefficientFrequencyBits (a ω t ε : ℚ) : ℕ :=
  rationalPrecisionBits (16 * ω * rationalFamilyRadius a ω *
    rationalFrequencySensitivity a ω t / ε)

def rationalCoefficientFrequency (a ω t ε : ℚ) : ℚ :=
  rationalFrequencyUpper a ω (rationalCoefficientFrequencyBits a ω t ε)

/-- Phase scaling before rational Taylor evaluation. -/
def rationalCoefficientPhaseScale (a ω t ε : ℚ) : ℕ :=
  rationalPrecisionBits (2 * |rationalCoefficientFrequency a ω t ε * t|)

/-- Enough rounding bits to pay for every subsequent squaring. -/
def rationalCoefficientPhasePrecision (a ω t ε : ℚ) : ℕ :=
  2 * rationalCoefficientPhaseScale a ω t ε + 2 +
    rationalPrecisionBits (16 * rationalFamilyRadius a ω ^ 2 / ε)

def rationalGeneratedPhase (a ω t ε : ℚ) : GaussianRat :=
  QuantumAlgorithmResearch.DenseHistory.rationalPhaseApprox
    (rationalCoefficientFrequency a ω t ε * t)
    (rationalCoefficientPhaseScale a ω t ε)
    (rationalCoefficientPhasePrecision a ω t ε)

/-- The finite coefficient table actually supplied to the numerical LCU. -/
def rationalGeneratedCoefficients (a ω t ε : ℚ) : ℚ × ℚ × ℚ :=
  let z := rationalGeneratedPhase a ω t ε
  let νhat := rationalCoefficientFrequency a ω t ε
  (z.1, ω * z.2 / νhat, a * z.2 / νhat)

/-- Numerical preparation precision, including its proved constant 128. -/
def rationalGeneratedPrepareBits (a ω ε : ℚ) : ℕ :=
  let R := rationalFamilyRadius a ω
  rationalPrecisionBits (1024 * R * (R + 1) / ε)

/-- A sharper computable lower endpoint reused for the amplification window. -/
def rationalTightFrequencyLower (a ω t ε : ℚ) : ℚ :=
  rationalCoefficientFrequency a ω t ε -
    ω / (2 : ℚ) ^ rationalCoefficientFrequencyBits a ω t ε

def rationalTightFamilyRadius (a ω t ε : ℚ) : ℚ :=
  1 + (ω + a) / rationalTightFrequencyLower a ω t ε

def rationalAmplificationBits (R : ℚ) : ℕ := rationalPrecisionBits (4 * R ^ 2)

/-- A fully rational failure tolerance selects a logarithmic retry budget. -/
def rationalRetryFuel (ζ : ℚ) : ℕ := 8 * rationalPrecisionBits (1 / ζ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling

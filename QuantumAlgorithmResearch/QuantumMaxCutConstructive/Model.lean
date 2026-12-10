import Mathlib.Data.Real.Basic
/-!
# Scalar model for the constructive Quantum Max-Cut research problem

These exact rational expressions describe a candidate scalar certificate.  This
module does not assert the Gaussian, matching, or quantum-state bridges needed
for an approximation algorithm.
-/

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

def targetRatio : ℝ := 6143 / 10000

def localGain : ℝ := 2139291 / 78110000000

def correlationLower (x : ℝ) : ℝ :=
  (904 / 1065) * x * (1 + x ^ 2 / 10 + 9 * x ^ 4 / 280 + 5 * x ^ 6 / 336)

def certificateGap (a x : ℝ) : ℝ :=
  871 / 1250 + (1137 / 1250) * x +
    (10208 + 7392 * x) * correlationLower x / 15625 - a * (1 + 3 * x)

def idealRatio : ℝ := 7679 / 12500

def finiteRatio : ℝ := 61431 / 100000

def positiveExcess (r : ℝ) : ℝ := max ((3 * r - 1) / 2) 0

/-- Twice the paper-normalized mixed per-edge energy lower bound.
The inputs `F` and `J` still require their Gaussian interpretation. -/
def mixtureNumerator (r F J : ℝ) : ℝ :=
  (22 / 25) * (1 + (24 / 25) ^ 2 * F +
    positiveExcess r * ((7 / 25) * (1 + (1 + 7 / 25) * F) + 2 * J)) +
  (1 - 22 / 25) * (1 + 3 * positiveExcess r)

/-- Rational tail envelope used only on the specified interior interval. -/
def tailMomentLower (r : ℝ) : ℝ := (1029 / 800000) * (1 - r) / (1 + r)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive

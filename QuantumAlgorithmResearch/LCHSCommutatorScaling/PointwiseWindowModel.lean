import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
/-!
# Computable Pointwise Amplification Window Model

This module defines the computable rational pointwise radius proxy, coefficient mass
proxy, dyadic amplification window schedule, unreduced common-scale integer/rational
window ratios, and ideal physical conditioning quantities from Lemma
`scalar:pointwise-window` ("Computable pointwise window") and Eq.
`scalar:window-integer-data` of
`scalar.tex`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Rational `ℓ₁` coefficient mass proxy `β = |c₀| + |c₁| + |c₂|`
(`scalar.tex`, Lemma `scalar:coefficient-error`). -/
def rationalNormProxy (c₀ c₁ c₂ : ℚ) : ℚ :=
  |c₀| + |c₁| + |c₂|

/-- Computable rational pointwise radius proxy `R̂_t = 2 + 2 |c₂|`
(`scalar.tex`, Eq. `scalar:pointwise-proxy`). -/
def rationalPointwiseProxy (c₂ : ℚ) : ℚ :=
  2 + 2 * |c₂|

/-- Computable rational window ratio `4 β R̂_t` driving the dyadic window search
(`scalar.tex`, Eq. `scalar:window-schedule`). -/
def rationalPointwiseWindowRatio (c₀ c₁ c₂ : ℚ) : ℚ :=
  4 * rationalNormProxy c₀ c₁ c₂ * rationalPointwiseProxy c₂

/-- Pointwise amplification window bit width `w = prec(4 β R̂_t)`
(`scalar.tex`, Eq. `scalar:window-schedule`). -/
def rationalPointwiseWindowBits (c₀ c₁ c₂ : ℚ) : ℕ :=
  rationalPrecisionBits (rationalPointwiseWindowRatio c₀ c₁ c₂)

/-- Dyadic pointwise amplification window `M = 2 ^ w`
(`scalar.tex`, Eq. `scalar:window-schedule`). -/
def rationalPointwiseWindow (c₀ c₁ c₂ : ℚ) : ℕ :=
  2 ^ rationalPointwiseWindowBits c₀ c₁ c₂

/-- Pointwise window bit width for the automatically generated rational coefficients
at physical parameters `(a, ω, t, ε)`. -/
def generatedPointwiseWindowBits (a ω t ε : ℚ) : ℕ :=
  let (c₀, c₁, c₂) := rationalGeneratedCoefficients a ω t ε
  rationalPointwiseWindowBits c₀ c₁ c₂

/-- Dyadic pointwise window `M = 2 ^ w` for the automatically generated rational
coefficients at physical parameters `(a, ω, t, ε)`. -/
def generatedPointwiseWindow (a ω t ε : ℚ) : ℕ :=
  let (c₀, c₁, c₂) := rationalGeneratedCoefficients a ω t ε
  rationalPointwiseWindow c₀ c₁ c₂

/-- Unreduced common-scale numerator sum `μ = |C₀| + |C₁| + |C₂|` for scaled
numerators `C_j = S₀ c_j` (`scalar.tex`, Eq. `scalar:window-integer-data`). -/
def unreducedCommonScaleMass (C₀ C₁ C₂ : ℚ) : ℚ :=
  |C₀| + |C₁| + |C₂|

/-- Unreduced common-scale window ratio `8 μ (S₀ + μ₂) / S₀²` with
`μ = |C₀| + |C₁| + |C₂|` and `μ₂ = |C₂|` (`scalar.tex`, Eq. `scalar:window-integer-data`). -/
def unreducedCommonScaleWindowRatio (S₀ C₀ C₁ C₂ : ℚ) : ℚ :=
  8 * (|C₀| + |C₁| + |C₂|) * (S₀ + |C₂|) / S₀ ^ 2

/-- Unreduced common-scale normalized ratio
`8 (|L| + |n₀| + |n₁|) ((|n₀| + |n₁| + |n₂|) + 2 |n₂|) / (|n₀| + |n₁| + |n₂|)²`
for a common scale `L` and scaled numerators `n_j = L c_j`. -/
def unreducedNormalizedWindowRatio (L n₀ n₁ n₂ : ℚ) : ℚ :=
  8 * (|L| + |n₀| + |n₁|) * ((|n₀| + |n₁| + |n₂|) + 2 * |n₂|) /
    (|n₀| + |n₁| + |n₂|) ^ 2

/-- Squared sharp Gram radius `χ_t = R_t² = (√(1 + γ₂²) + |γ₂|)²`
(`scalar.tex`, Eq. `scalar:pointwise-radius`). -/
noncomputable def sharpPointwiseFactor (γ₂ : ℝ) : ℝ :=
  (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) ^ 2

/-- Exact physical frequency `ν = √(ω² - a²)` on the oscillatory branch. -/
noncomputable def exactPhysicalFrequency (a ω : ℝ) : ℝ :=
  Real.sqrt (ω ^ 2 - a ^ 2)

/-- Exact ideal real coefficients `(γ₀, γ₁, γ₂) = (cos(ν t), ω sin(ν t)/ν, a sin(ν t)/ν)`
at physical parameters `(a, ω, t)` (`scalar.tex`, Section 2.3). -/
noncomputable def exactPhysicalCoefficients (a ω t : ℝ) : ℝ × ℝ × ℝ :=
  let ν := exactPhysicalFrequency a ω
  (Real.cos (ν * t), ω * (Real.sin (ν * t) / ν), a * (Real.sin (ν * t) / ν))

/-- Ideal real coefficient `ℓ₁` mass `|γ₀| + |γ₁| + |γ₂|`. -/
noncomputable def idealCoefficientMass (γ₀ γ₁ γ₂ : ℝ) : ℝ :=
  |γ₀| + |γ₁| + |γ₂|

/-- Pointwise `ℓ₁` error `δ = |c₀ - γ₀| + |c₁ - γ₁| + |c₂ - γ₂|` between rational
approximations `(c₀, c₁, c₂)` and ideal coefficients `(γ₀, γ₁, γ₂)`. -/
noncomputable def pointwiseCoefficientError (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ) : ℝ :=
  |(c₀ : ℝ) - γ₀| + |(c₁ : ℝ) - γ₁| + |(c₂ : ℝ) - γ₂|

end QuantumAlgorithmResearch.LCHSCommutatorScaling

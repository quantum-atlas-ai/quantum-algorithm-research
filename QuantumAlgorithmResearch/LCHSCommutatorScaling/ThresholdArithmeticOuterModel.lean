import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Sqrt
/-!
# Dyadic-Envelope Arithmetic and Threshold Outer Block Encodings Model

This module defines the dyadic Cauchy proposal probabilities and interval mass sum, the arithmetic
outer block normalizers, clamped complementary amplitude, and scaled block error budget, and the
dyadic threshold outer block row error and state-compiler error budget from
`arithmetic_outer_block.tex`
and
`threshold_outer_block.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter

open scoped BigOperators

/-! ## Section 1: Dyadic Cauchy Proposal Envelope (`lem:dyadic-cauchy-proposal`) -/

/-- Central interval point probability `1 / (4 B_0)` (`arithmetic_outer_block.tex`, line 34). -/
def centralProposalProb (B0 : ℝ) : ℝ :=
  1 / (4 * B0)

/-- Level-`s` dyadic interval point probability `1 / (8 B_0 4^s)`
(`arithmetic_outer_block.tex`, line 35). -/
def levelProposalProb (B0 : ℝ) (s : ℕ) : ℝ :=
  1 / (8 * B0 * (4 : ℝ) ^ s)

/-- Unnormalized Cauchy grid ratio `r_j = D / (D² + j²)`
(`arithmetic_outer_block.tex`, Lemma `lem:dyadic-cauchy-proposal`, lines 15 and 69). -/
def cauchyGridPointRatio (D j : ℝ) : ℝ :=
  D / (D ^ 2 + j ^ 2)

/-- Total probability mass of the central interval (`1 / 2`), the `s_*` pairs of level-`s`
intervals (`2 · 2⁻ˢ⁻³` each), and the dummy outcome (`2⁻ˢ_*⁻¹`)
(`arithmetic_outer_block.tex`, lines 25–33). -/
def dyadicIntervalMassSum (s_star : ℕ) : ℝ :=
  1 / 2 + (∑ s ∈ Finset.range s_star, 2 * (1 / 2 : ℝ) ^ (s + 3)) + (1 / 2 : ℝ) ^ (s_star + 1)

/-! ## Section 2: Arithmetic Outer Block Normalizers & Error Budget (`thm:arithmetic-outer-block`) -/

/-- Gaussian outer block normalizer `C_G = 8` (`arithmetic_outer_block.tex`, line 58). -/
def gaussianOuterNormalizer : ℝ :=
  8

/-- Tapered outer block normalizer `C_β = 32` (`arithmetic_outer_block.tex`, line 58). -/
def taperedOuterNormalizer : ℝ :=
  32

/-- Complementary acceptance amplitude `√(1 - a_j)` for a clamped acceptance probability
`a_j ∈ [0, 15 / 16]` (`arithmetic_outer_block.tex`, lines 84 and 120–123). -/
def clampedCompAmplitude (a_j : ℝ) : ℝ :=
  Real.sqrt (1 - a_j)

/-- Unitary conjugate block perturbation bound `2 ‖Ã - A‖ + ‖S̃ - S‖`
(`arithmetic_outer_block.tex`, lines 150–153). -/
def conjugateBlockPerturbation (err_A err_S : ℝ) : ℝ :=
  2 * err_A + err_S

/-- Arithmetic outer state-compiler grid/simulation accuracy `η = ε_state τ_0 / 64`
(`arithmetic_outer_block.tex`, line 176). -/
def arithmeticOuterEta (eps_state tau_0 : ℝ) : ℝ :=
  eps_state * tau_0 / 64

/-- Arithmetic outer preparation/phase tolerance `δ = ε_state τ_0 / (2¹⁸ C)` (`2¹⁸ = 262144`)
(`arithmetic_outer_block.tex`, line 177). -/
def arithmeticOuterDelta (eps_state tau_0 C : ℝ) : ℝ :=
  eps_state * tau_0 / (262144 * C)

/-- Arithmetic outer scaled successful-block error bound `2 η + 4 C δ`
(`arithmetic_outer_block.tex`, line 185). -/
def arithmeticScaledBlockError (eta C delta : ℝ) : ℝ :=
  2 * eta + 4 * C * delta

/-! ## Section 3: Dyadic Threshold Outer Block Row Error & State Budget (`prop:threshold-outer-block`) -/

/-- Dyadic threshold Gaussian normalizer `C = 32` (`threshold_outer_block.tex`, line 27). -/
def thresholdGaussianNormalizer : ℝ :=
  32

/-- Dyadic threshold tapered normalizer `C = 128` (`threshold_outer_block.tex`, line 27). -/
def thresholdTaperedNormalizer : ℝ :=
  128

/-- Per-entry Cartesian threshold quantization error bound `2⁻ᵘ + 4 · 2⁻ᵘ⁻⁴`
(`threshold_outer_block.tex`, line 71). -/
def thresholdEntryRoundingBound (u : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ u + 4 * (1 / 2 : ℝ) ^ (u + 4)

/-- Total Cartesian row `ℓ_1` error bound `ζ_u = 2 C 2⁻ᵘ`
(`threshold_outer_block.tex`, Eq. `eq:threshold-row-error`, line 32). -/
def zeta_u (C : ℝ) (u : ℕ) : ℝ :=
  2 * C * (1 / 2 : ℝ) ^ u

/-- Dyadic threshold state-compiler scaled block error bound `2 η + ζ_u + ε_state τ_0 / 2¹²`
(`2¹² = 4096`, `threshold_outer_block.tex`, line 142). -/
def thresholdScaledBlockError (eta zeta eps_state tau_0 : ℝ) : ℝ :=
  2 * eta + zeta + eps_state * tau_0 / 4096

end QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
/-!
# Coloring-Input and Cut-Truncation State Compilers Model

This module defines the survival lower bounds, product-state error bounds, low-excitation
normalizers and error budgets, two-sided cut-smoothing differential energy and tail bounds,
rational cut-selector expressions, cubic OAA segment error bounds, five-part cut state-compiler
error budgets, and single-channel norm-loss quadratic forms from
`coloring_state_comparison.tex`
and
`cut_state_compiler.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler

/-! ## Section 1: Coloring-Input Survival, Product Baseline & Low-Excitation Compiler -/

/-- Coloring survival lower bound `1 - N ω² T² / 2` (`coloring_state_comparison.tex`,
Lemma `lem:coloring-survival`, line 28). -/
def coloringSurvivalLowerBound (N : ℕ) (ω T : ℝ) : ℝ :=
  1 - (N : ℝ) * ω ^ 2 * T ^ 2 / 2

/-- Vector error upper bound `e_prod` for the coloring-gauge product approximation
(`coloring_state_comparison.tex`, Proposition `prop:coloring-product-baseline`,
Eq. `eq:coloring-product-error`, line 54). -/
def coloringProductError (sqrtE sqrtAadj : ℝ) (E : ℕ) (ω T : ℝ) : ℝ :=
  4 * (sqrtE * ω ^ 2 * T ^ 3 / 3 + sqrtAadj * |ω| ^ 3 * T ^ 4 / 4 + (E : ℝ) * ω ^ 4 * T ^ 5 / 5)

/-- Full trace-norm error bound `8 e_prod` after normalizing a state with true output norm `≥ 1 / 2`
(`coloring_state_comparison.tex`, line 60). -/
def coloringNormalizedTraceError (e_prod : ℝ) : ℝ :=
  8 * e_prod

/-- Diagonal block normalizer `α_D = max{1, 2 Δ d}` for the low-excitation compressed generator
(`coloring_state_comparison.tex`, Eq. `eq:excitation-normalizer`, line 137). -/
def excitationDiagonalNormalizer (Δ d : ℕ) : ℕ :=
  max 1 (2 * Δ * d)

/-- Total block normalizer `α = α_D + ω β_v` for the low-excitation compressed generator
(`coloring_state_comparison.tex`, Eq. `eq:excitation-normalizer`, line 136). -/
def excitationBlockNormalizer (Δ d : ℕ) (ω β_v : ℝ) : ℝ :=
  (excitationDiagonalNormalizer Δ d : ℝ) + ω * β_v

/-- Three-part unnormalized error sum (excitation truncation, Taylor tail, and word synthesis)
(`coloring_state_comparison.tex`, Theorem `thm:coloring-low-excitation-compiler`, lines 218–238). -/
def excitationUnnormalizedError (trunc_err taylor_err synth_err : ℝ) : ℝ :=
  trunc_err + taylor_err + synth_err

/-- Duhamel survival lower bound `a_0 - 2 δ_pert` for an unknown low-excitation source
(`coloring_state_comparison.tex`, Corollary `cor:unknown-low-excitation-source`, lines 295–301). -/
def unknownSourceSurvivalBound (a_0 δ_pert : ℝ) : ℝ :=
  a_0 - 2 * δ_pert

/-! ## Section 2: Cut Smoothing, Rational Cut Selector, Short Taylor-OAA & Cut Compiler -/

/-- Differential energy quadratic expression `-D_val + 2 s √(2 n D_val)` in the two-sided
cut-smoothing proof (`cut_state_compiler.tex`, Lemma `lem:cut-smoothing`, lines 65–68). -/
def cutDifferentialEnergyExpr (D_val s : ℝ) (n : ℕ) : ℝ :=
  -D_val + 2 * s * Real.sqrt (2 * (n : ℝ) * D_val)

/-- Two-sided cut tail bound `exp(B(T) σ² - T (R + 1))`
(`cut_state_compiler.tex`, Eq. `eq:cut-two-sided-tail`, line 41). -/
def cutTwoSidedTailBound (B_T σ_sq T : ℝ) (R : ℕ) : ℝ :=
  Real.exp (B_T * σ_sq - T * ((R : ℝ) + 1))

/-- Combined binary cutoff exponent `L_* = 2 H_B + b_*`
(`cut_state_compiler.tex`, Proposition `prop:cut-rational-cutoff`, line 154). -/
def cutRationalCutoffExponent (H_B b_star : ℕ) : ℕ :=
  2 * H_B + b_star

/-- Rational cut-selector error bound `4^(H_B) (1 + β T) 2^(-L_*)`
(`cut_state_compiler.tex`, Proposition `prop:cut-rational-cutoff`, line 172). -/
def cutRationalSelectorBound (H_B b_star : ℕ) (β T : ℝ) : ℝ :=
  (4 : ℝ) ^ H_B * (1 + β * T) * (2 : ℝ)⁻¹ ^ (cutRationalCutoffExponent H_B b_star)

/-- Scalar cubic OAA polynomial `(3 x - x³) / 2` for one Taylor segment
(`cut_state_compiler.tex`, Lemma `lem:cut-taylor-segments`, line 381). -/
def cubicOAAPolynomial (x : ℝ) : ℝ :=
  (3 * x - x ^ 3) / 2

/-- Multi-segment Taylor-OAA error bound `12 a 8⁻ᴶ` across `a` segments of order `J`
(`cut_state_compiler.tex`, Lemma `lem:cut-taylor-segments`, line 394). -/
def cutSegmentOAAErrorBound (a J : ℕ) : ℝ :=
  12 * (a : ℝ) * (8 : ℝ)⁻¹ ^ J

/-- Five-part scaled physical block error sum (cut truncation, weighted node error, Gaussian grid,
finite row, and word synthesis) in Theorem `thm:cut-finite-state`
(`cut_state_compiler.tex`, lines 459–470). -/
def cutFivePartBlockError
    (trunc_err weighted_node_err grid_err row_err synth_err : ℝ) : ℝ :=
  trunc_err + weighted_node_err + grid_err + row_err + synth_err

/-- Single-channel norm-loss quadratic form `A_λ y² - 2 B_λ y + G_λ` as a function of the initial
bright component `y` (`cut_state_compiler.tex`, Proposition `prop:cut-three-path-window`,
lines 600–615). -/
def channelNormLossQuadratic (A_lam B_lam G_lam y : ℝ) : ℝ :=
  A_lam * y ^ 2 - 2 * B_lam * y + G_lam

/-- Minimum channel norm-loss coefficient `G_λ - B_λ² / A_λ` achieved at `y = B_λ / A_λ`
(`cut_state_compiler.tex`, Proposition `prop:cut-three-path-window`, line 614). -/
def channelNormLossMin (A_lam B_lam G_lam : ℝ) : ℝ :=
  G_lam - B_lam ^ 2 / A_lam

end QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler

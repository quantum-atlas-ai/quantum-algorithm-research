import QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScalingModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
/-!
# Bounded-Component and Uniform Open-Path Output-Window Model

This module defines the component Schur channel coefficients, single-particle Majorana
perturbation bounds, iterated Schwarz product factors, and open-path quadratic decay
coefficients from Proposition `prop:bounded-component-window` and Theorem
`thm:uniform-open-path-window` of
`output_window_scaling.tex`
(lines 121–321).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow

open scoped BigOperators

/-! ## Section 1: Bounded-Component Schur Channel Sum & Window Criterion -/

/-- Component Schur quadratic coefficient `Θ_C = ∑ v ∈ C, channelWeight v`
(`output_window_scaling.tex`, Eq. `eq:component-schur-coefficient`, line 134). -/
def componentSchurCoeff {V : Type*} (C : Finset V) (channelWeight : V → ℝ) : ℝ :=
  ∑ v ∈ C, channelWeight v

/-- Single-component cubic Taylor decay expression `c₂ η ω² - C₃ |ω|³`. -/
def componentDecayExponent (c2 η C3 ω : ℝ) : ℝ :=
  c2 * η * ω ^ 2 - C3 * |ω| ^ 3

/-- Total lower-bound decay exponent `(1 / 2) c₂ η m_bad ω²` across `m_bad` vertices in
components of size at least three (`output_window_scaling.tex`, Proposition
`prop:bounded-component-window`, line 150). -/
def badComponentsTotalExponent (c2 η : ℝ) (m_bad : ℕ) (ω : ℝ) : ℝ :=
  (1 / 2) * c2 * η * (m_bad : ℝ) * ω ^ 2

/-- Explicit coloring-source lower window `exp(-T² m_bad ω²)`
(`output_window_scaling.tex`, line 153). -/
def componentSurvivalLowerBound (T : ℝ) (m_bad : ℕ) (ω : ℝ) : ℝ :=
  Real.exp (-T ^ 2 * (m_bad : ℝ) * ω ^ 2)

/-! ## Section 2: Open-Path Single-Particle Perturbation & Schwarz Product Bound -/

/-- Single-particle Majorana generator perturbation norm `‖A(z) - A₀‖ = 2 zMax`
(`output_window_scaling.tex`, Eq. `eq:path-single-particle-bound`, line 220). -/
def pathDiagonalDefectNorm (zMax : ℝ) : ℝ :=
  2 * zMax

/-- Polydisk analyticity radius `min (1 / 4) (c_T / (12 * T))` for the open-path Riesz
projector and principal logarithm (`output_window_scaling.tex`, lines 238–241 and 267). -/
def pathDiskRadius (c_T T : ℝ) : ℝ :=
  min (1 / 4) (c_T / (12 * T))

/-- Coordinate Schwarz factor `|z_j| / r_T` in the iterated one-variable Schwarz bound for the
two-dimensional near-zero edge block (`output_window_scaling.tex`, Eq. `eq:path-edge-schwarz`). -/
def schwarzCoordFactor (z_j r_T : ℝ) : ℝ :=
  |z_j| / r_T

/-- `N`-fold iterated Schwarz product `∏ j : Fin N, (|z j| / r_T)`
(`output_window_scaling.tex`, Eq. `eq:path-edge-schwarz`, line 288). -/
def schwarzProductFactor (N : ℕ) (z : Fin N → ℝ) (r_T : ℝ) : ℝ :=
  ∏ j : Fin N, schwarzCoordFactor (z j) r_T

/-! ## Section 3: Open-Path Quadratic Coefficient `Θ_N = 2 d₂ + (N - 2) d₄` -/

/-- Open-path second-order Schur coefficient `Θ_N = 2 d₂ + (N - 2) d₄` for an `N`-vertex path
with two degree-1 endpoints and `N - 2` degree-2 interior vertices
(`output_window_scaling.tex`, lines 303 and 310). -/
def openPathTheta (N : ℕ) (d2 d4 : ℝ) : ℝ :=
  2 * d2 + ((N : ℝ) - 2) * d4

/-- Open-path gapped decay exponent `Θ_N ω² - C_T' N |ω|³`
(`output_window_scaling.tex`, lines 309–313). -/
def openPathDecayExponent (N : ℕ) (d2 d4 C_T_prime ω : ℝ) : ℝ :=
  openPathTheta N d2 d4 * ω ^ 2 - C_T_prime * (N : ℝ) * |ω| ^ 3

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow

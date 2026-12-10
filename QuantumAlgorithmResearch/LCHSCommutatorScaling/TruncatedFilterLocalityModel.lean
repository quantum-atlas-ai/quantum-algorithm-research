import QuantumAlgorithmResearch.LCHSCommutatorScaling.ZeroFieldFilterModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
/-!
# Time-Truncated Filter Decomposition and Finite-Radius Duhamel Cone Model

This module defines the time-truncated right-logarithmic filter tail factors, logarithmic
cutoff horizon, finite-cone Duhamel piece/remainder bounds, and short-time Dyson convergence
parameters from Proposition `prop:finite-field-truncated-filter-locality`
("Time-truncated filter decomposition and finite-radius Duhamel cone approximation at
finite `ω`") of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-- Exponential long-time filter tail factor `(1 / 12) * exp(-2 π T_*)`
(`general_graph_normal_form.tex`, Eq. `eq:truncated-filter-tail-bound`). -/
def truncatedFilterTailFactor (T_star : ℝ) : ℝ :=
  (1 / 12) * Real.exp (-2 * Real.pi * T_star)

/-- Geometric-series long-time filter tail factor
`exp(-2 π T_*) / (2 π² (1 - exp(-2 π T_*)))`
(`general_graph_normal_form.tex`, Eq. `eq:truncated-filter-tail-bound`). -/
def truncatedFilterGeometricTailFactor (T_star : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * T_star) /
    (2 * Real.pi ^ 2 * (1 - Real.exp (-2 * Real.pi * T_star)))

/-- First-moment long-time filter tail factor
`(2 π T_* + 1) exp(-2 π T_*) / (2 π³ (1 - exp(-2 π T_*)))`
(`general_graph_normal_form.tex`, line 552). -/
def truncatedFilterFirstMomentTailFactor (T_star : ℝ) : ℝ :=
  (2 * Real.pi * T_star + 1) * Real.exp (-2 * Real.pi * T_star) /
    (2 * Real.pi ^ 3 * (1 - Real.exp (-2 * Real.pi * T_star)))

/-- Logarithmic filter cutoff `T_* = (1 / (2 π)) * log(N / ε_tail)`
(`general_graph_normal_form.tex`, line 600). -/
def logarithmicFilterCutoff (N ε_tail : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log (N / ε_tail)

/-- Short-time Dyson convergence horizon
`T_conv(Δ, γ_ω, μ') = 1 / (4 (Δ + 1) exp(μ' + 1) γ_ω)`
(`general_graph_normal_form.tex`, Eq. `eq:short-time-dyson-window`). -/
def dysonConvergenceRadius (Δ γ_ω μ' : ℝ) : ℝ :=
  1 / (4 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω)

/-- Dimensionless Dyson expansion ratio
`z = 2 (Δ + 1) exp(μ' + 1) γ_ω |t|` (`general_graph_normal_form.tex`, line 657). -/
def dysonExpansionRatio (Δ γ_ω μ' t : ℝ) : ℝ :=
  2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t|

/-- Order-`k` Duhamel cone piece and remainder bound
`choose(q + k - 1, k) * (2 (Δ + 1) γ_ω |t|) ^ k * normX`
for a seed core of cardinality `q = |Q| ≥ 1`
(`general_graph_normal_form.tex`, Eqs. `eq:duhamel-piece-norm-bound` and `eq:duhamel-remainder-bound`). -/
def duhamelStepBound (q k : ℕ) (Δ γ_ω t normX : ℝ) : ℝ :=
  (Nat.choose (q + k - 1) k : ℝ) * (2 * (Δ + 1) * γ_ω * |t|) ^ k * normX

/-- Short-time Dyson core-weight amplification factor `(1 / (1 - z)) ^ m * exp m`
for a seed core of size `m = |Q|`. -/
def shortTimeCoreAmplificationFactor (z : ℝ) (m : ℕ) : ℝ :=
  (1 / (1 - z)) ^ m * Real.exp (m : ℝ)

/-- Extensive global operator-norm bound `(1 / (12 e)) * exp(-2 π T_*) * C * N`
for the excluded long-time filter tail (`general_graph_normal_form.tex`, line 599). -/
def excludedFilterTailExtensiveBound (T_star C : ℝ) (N : ℕ) : ℝ :=
  (1 / (12 * Real.exp 1)) * Real.exp (-2 * Real.pi * T_star) * C * (N : ℝ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling

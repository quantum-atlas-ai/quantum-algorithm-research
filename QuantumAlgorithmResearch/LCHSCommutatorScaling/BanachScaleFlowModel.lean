import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
/-!
# Banach-Scale Ovsyannikov Commutator Bounds and Finite-Horizon Flow Map — Model

This module defines the step-splitting width, factorial-power cancellation ratio,
symmetric and single-scale Ovsyannikov commutator bounds, Banach-scale Dyson ratio
and partial Dyson filter sums, and the finite-horizon right-logarithmic flow map
core-norm bounds from Proposition `prop:banach-scale-finite-horizon-flow` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow

open scoped BigOperators

/-! ## Section 1: Ovsyannikov Step-Splitting & Factorial-Power Ratio -/

/-- Equal-increment step width `δ_μ = (μ - μ') / k` for partitioning `[μ', μ]` into `k` steps
(`general_graph_normal_form.tex`, line 932). -/
def ovsyannikovStepWidth (μ μ' : ℝ) (k : ℕ) : ℝ :=
  (μ - μ') / (k : ℝ)

/-- Factorial-power cancellation ratio `k^k / (exp(k) * k!)` appearing in the `k`-fold
Ovsyannikov Dyson commutator estimate (`general_graph_normal_form.tex`, Eq. `eq:banach-scale-dyson-term`). -/
def factorialPowerRatio (k : ℕ) : ℝ :=
  (k : ℝ) ^ k / (Real.exp (k : ℝ) * (k.factorial : ℝ))

/-! ## Section 2: Symmetric & Single-Scale Ovsyannikov Commutator Bounds -/

/-- Single-scale Ovsyannikov commutator loss factor `4 (Δ + 1) / (e (μ - μ'))`
(`general_graph_normal_form.tex`, Eq. `eq:ovsyannikov-commutator-bound`). -/
def ovsyannikovScaleLossFactor (Δ μ μ' : ℝ) : ℝ :=
  4 * (Δ + 1) / (Real.exp 1 * (μ - μ'))

/-- Symmetric Ovsyannikov commutator bound
`(2 (Δ + 1) / (e (μ - μ'))) * (x_μ * w_{μ'} + w_μ * x_{μ'})`
(`general_graph_normal_form.tex`, Eq. `eq:ovsyannikov-commutator-bound`). -/
def ovsyannikovSymBound (Δ μ μ' w_μ w_μ' x_μ x_μ' : ℝ) : ℝ :=
  (2 * (Δ + 1) / (Real.exp 1 * (μ - μ'))) * (x_μ * w_μ' + w_μ * x_μ')

/-- Single-scale Ovsyannikov commutator bound
`(4 (Δ + 1) / (e (μ - μ'))) * w_μ * x_μ`
(`general_graph_normal_form.tex`, Eq. `eq:ovsyannikov-commutator-bound`). -/
def ovsyannikovScaleBound (Δ μ μ' w_μ x_μ : ℝ) : ℝ :=
  (4 * (Δ + 1) / (Real.exp 1 * (μ - μ'))) * w_μ * x_μ

/-- Zero-field diagonal commutator bound `(4 Δ T / (e (μ - μ'))) * x_μ`
(`general_graph_normal_form.tex`, line 839). -/
def zeroFieldAdLossBound (Δ T μ μ' x_μ : ℝ) : ℝ :=
  (4 * Δ * T / (Real.exp 1 * (μ - μ'))) * x_μ

/-! ## Section 3: Banach-Scale Finite-Horizon Dyson Contraction -/

/-- Banach-scale Ovsyannikov Dyson ratio
`ρ = 4 (Δ + 1) T_* w_μ / (μ - μ')`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-dyson-ball`). -/
def ovsyannikovDysonRatio (Δ T_star μ μ' w_μ : ℝ) : ℝ :=
  4 * (Δ + 1) * T_star * w_μ / (μ - μ')

/-- Raw `k`-simplex Ovsyannikov product before factorial-power cancellation:
`(T_*^k / k!) * (4 (Δ + 1) k w_μ / (e (μ - μ')))^k`
(`general_graph_normal_form.tex`, lines 852–856 and 937–941). -/
def ovsyannikovIteratedSimplexTerm (Δ T_star μ μ' w_μ : ℝ) (k : ℕ) : ℝ :=
  (T_star ^ k / (k.factorial : ℝ)) *
    (4 * (Δ + 1) * (k : ℝ) * w_μ / (Real.exp 1 * (μ - μ'))) ^ k

/-- Partial Dyson filter sum `∑_{k=0}^K (1 / 12) ρ^k x_μ`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-finite-horizon-contraction`). -/
def banachScalePartialDysonFilterSum (ρ x_μ : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (1 / 12 : ℝ) * ρ ^ k * x_μ

/-- Closed-form finite-horizon Dyson filter bound `(1 / (12 (1 - ρ))) * x_μ`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-finite-horizon-contraction`). -/
def banachScaleDysonFilterBound (ρ x_μ : ℝ) : ℝ :=
  (1 / (12 * (1 - ρ))) * x_μ

/-! ## Section 4: Finite-Horizon Right-Logarithmic Flow Map Bounds -/

/-- Core-norm majorant `2 a_μ |ω| / (1 - r_μ |ω|)` for the odd logarithmic source `C_-(ω)`. -/
def cMinusCoreBound (a_μ r_μ ω : ℝ) : ℝ :=
  2 * a_μ * |ω| / (1 - r_μ * |ω|)

/-- Core-norm majorant `2 a_μ / (1 - r_μ |ω|)` for the even logarithmic source `C_+(ω)`. -/
def cPlusCoreBound (a_μ r_μ ω : ℝ) : ℝ :=
  2 * a_μ / (1 - r_μ * |ω|)

/-- Perturbed commutator scale-loss factor
`(8 Δ T + 4 (Δ + 1) w_μ) / (e ν)` for scale step width `ν > 0`
(`general_graph_normal_form.tex`, line 895). -/
def perturbedAdLossFactor (Δ T ν w_μ : ℝ) : ℝ :=
  (8 * Δ * T + 4 * (Δ + 1) * w_μ) / (Real.exp 1 * ν)

/-- Outer double-commutator scale-loss factor across two half-steps of total width `ν_2 = μ' - μ''`:
`(8 Δ T / (e ν_2) + 8 (Δ + 1) w_μ / (e ν_2))^2`
(`general_graph_normal_form.tex`, lines 952–960). -/
def outerDoubleCommFactor (Δ T ν_2 w_μ : ℝ) : ℝ :=
  (8 * Δ * T / (Real.exp 1 * ν_2) + 8 * (Δ + 1) * w_μ / (Real.exp 1 * ν_2)) ^ 2

/-- Complete finite-horizon right-logarithmic flow map core-norm bound `M_W(ν_1, ν_2)`
combining the direct source `cPlus_{μ''}`, the single commutator `(1/2) [2TL + W, C_-(ω)]`
across width `ν_1 + ν_2 = μ - μ''`, and the outer double commutator of the local filter across
width `ν_2 = μ' - μ''` with Dyson filter contraction `(12 (1 - ρ))⁻¹`
(`general_graph_normal_form.tex`, Eq. `eq:finite-horizon-flow-map-bound`). -/
def finiteHorizonFlowCoreBound
    (Δ T ν_1 ν_2 w_μ ρ cPlus_μ'' cMinus_μ cPlus_μ : ℝ) : ℝ :=
  cPlus_μ'' +
    (1 / 2) * perturbedAdLossFactor Δ T (ν_1 + ν_2) w_μ * cMinus_μ +
    (1 / (12 * (1 - ρ))) * outerDoubleCommFactor Δ T ν_2 w_μ * cPlus_μ

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BanachScaleFlow

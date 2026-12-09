import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Positive-Kernel Commutator Resolution and Generator-Error Flow — Model

This module defines the tail integral expressions and majorants for the first-order
Bernoulli derivative kernel `κ_1(t)` (`kappa1TailExact`, `kappa1TailRationalBound`,
`kappa1TailSimpleBound`), the five-term commutator and tail upper bound for the
generator-error flow ODE (`errorFlowCommutatorBound`, `errorFlowTotalBound`,
`errorFlowRiccatiRate`), and the connected-core and extensive global operator-norm bounds
for the inner trajectory `Y_{[m]}(ω, s)` (`innerTrajectoryCoreBound`,
`innerTrajectoryGlobalBound`) from Proposition `prop:first-order-commutator-error-flow` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow

/-! ## Section 1: Positive Kernel `κ_1(t)` Tail Integral Bounds -/

/-- Exact integration-by-parts tail identity `2 T_* κ(T_*) + Li_2(e^{-2 π T_*}) / (2 π^2)` for
`2 ∫_{T_*}^∞ κ_1(t) dt` (`general_graph_normal_form.tex`,
Eq. `eq:kappa1-tail-exact-and-exponential-bound`). -/
def kappa1TailExact (T_star kappaTStar li2Val : ℝ) : ℝ :=
  2 * T_star * kappaTStar + li2Val / (2 * Real.pi ^ 2)

/-- Rational-exponential majorant `(T_* / π + 1 / (2 π^2)) (e^{-2 π T_*} / (1 - e^{-2 π T_*}))`
for `2 ∫_{T_*}^∞ κ_1(t) dt` (`general_graph_normal_form.tex`,
Eq. `eq:kappa1-tail-exact-and-exponential-bound`). -/
def kappa1TailRationalBound (T_star : ℝ) : ℝ :=
  (T_star / Real.pi + 1 / (2 * Real.pi ^ 2)) *
    (Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star)))

/-- Simple exponential majorant `(2 / π^2) e^{-π T_*}` for `2 ∫_{T_*}^∞ κ_1(t) dt`
(`general_graph_normal_form.tex`, Eq. `eq:kappa1-tail-exact-and-exponential-bound`). -/
def kappa1TailSimpleBound (T_star : ℝ) : ℝ :=
  (2 / Real.pi ^ 2) * Real.exp (-Real.pi * T_star)

/-! ## Section 2: Unconditional Global Operator-Norm Error-Flow Differential Inequality -/

/-- Five-term commutator and tail upper bound on the right-hand side of the generator-error
differential inequality (`general_graph_normal_form.tex`,
Eq. `eq:unconditional-global-error-flow-inequality`). -/
def errorFlowCommutatorBound
    (commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ) : ℝ :=
  (1 / 2) * commCMinus +
    (1 / 12) * doubleCommHm +
    (1 / 12) * doubleCommDeltaH +
    (1 / 12) * supTrajComm +
    (4 / Real.pi ^ 2) * Real.exp (-Real.pi * T_star) * deltaHNorm * y0Norm

/-- Complete derivative upper bound `‖R_{[m], ∞}(ω)‖ + errorFlowCommutatorBound ...` for
`‖∂_ω ΔH_{[m]}(ω)‖` (`general_graph_normal_form.tex`,
Eq. `eq:unconditional-global-error-flow-inequality`). -/
def errorFlowTotalBound
    (picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ) :
    ℝ :=
  picardNorm +
    errorFlowCommutatorBound
      commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm

/-- Combined linear growth rate `(1/2) L_minus + (1/12) L_hm + (1/12) L_traj + (4 / π^2) e^{-π T_*} y0Norm`
when the linear commutators of `ΔH` are bounded by `L_minus ‖ΔH‖`, `L_hm ‖ΔH‖`, and `L_traj ‖ΔH‖`. -/
def errorFlowRiccatiRate (L_minus L_hm L_traj T_star y0Norm : ℝ) : ℝ :=
  (1 / 2) * L_minus +
    (1 / 12) * L_hm +
    (1 / 12) * L_traj +
    (4 / Real.pi ^ 2) * Real.exp (-Real.pi * T_star) * y0Norm

/-! ## Section 3: Connected-Core Locality of the Inner Trajectory `Y_{[m]}(ω, s)` -/

/-- Banach-scale Dyson contraction bound `y0CoreNorm / (1 - ρ)` for the inner trajectory
`Y_{[m]}(ω, s) = e^{i s H_{[m]}(ω)} Y_0(ω) e^{-i s H_{[m]}(ω)}` on `|s| ≤ T_*`
(`general_graph_normal_form.tex`, Eq. `eq:inner-trajectory-core-bound`). -/
def innerTrajectoryCoreBound (ρ y0CoreNorm : ℝ) : ℝ :=
  y0CoreNorm / (1 - ρ)

/-- Extensive global operator-norm bound `2 exp(-μ'') y0CoreNorm N` for `Y_{[m]}(ω, s)`
when `ρ ≤ 1 / 2` (`general_graph_normal_form.tex`, Eq. `eq:inner-trajectory-core-bound`). -/
def innerTrajectoryGlobalBound (μ_double_prime y0CoreNorm : ℝ) (N : ℕ) : ℝ :=
  2 * Real.exp (-μ_double_prime) * y0CoreNorm * (N : ℝ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow

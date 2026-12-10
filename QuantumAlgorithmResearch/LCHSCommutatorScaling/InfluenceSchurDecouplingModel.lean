import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Connected-Core Pauli Influence Bounds, Anchored-Remainder Flow, and Schur Decoupling — Model

This module defines the algebraic and spectral quantities for Proposition
`prop:influence-flow-and-schur-decoupling` of
`general_graph_normal_form.tex`
(lines 2504–2710):
1. Unconditional single-site and two-site Pauli influence bounds on `{B_μ}_{μ>0}` and on the
   Picard-regularized shift `Φ_{[m], T_*}(ω)` (`coreXYInfluenceBound`, `coreSiteInfluenceBound`,
   `corePairInfluenceBound`, `regularizedShiftCoreRemainder`,
   `regularizedShiftSiteInfluenceBound`, `regularizedShiftPairInfluenceBound`).
2. Right-hand side of the anchored-remainder influence-driven differential inequality
   (`anchoredRemainderFlowRHS`).
3. Disjoint-core dark-bright coupling bounds and extensive Schur-complement virtual-excitation
   shift bound (`darkBrightSingleStateSqBound`, `darkBrightCouplingBound`, `darkSchurShiftBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling

/-! ## Section 1: Unconditional Single-Site and Two-Site Pauli Influence Bounds on `{B_μ}_{μ>0}` -/

/-- Dephasing (`X, Y`) single-site Pauli influence bound `e^{-μ} C_core N`
(`general_graph_normal_form.tex`, Eq. `eq:core-operator-influence-bounds`). -/
def coreXYInfluenceBound (mu C_core N : ℝ) : ℝ :=
  Real.exp (-mu) * C_core * N

/-- Full single-site Pauli influence bound `(Δ + 3 / 2) e^{-μ} C_core N` for `Σ_{site}(Z)`
(`general_graph_normal_form.tex`, Eq. `eq:core-operator-influence-bounds`). -/
def coreSiteInfluenceBound (Delta mu C_core N : ℝ) : ℝ :=
  (Delta + 3 / 2) * Real.exp (-mu) * C_core * N

/-- Two-site Pauli correlation influence bound `(9 (Δ + 1)^2 / (4 e μ)) C_core N` for `Σ_{pair}(Z)`
(`general_graph_normal_form.tex`, Eq. `eq:core-operator-influence-bounds`). -/
def corePairInfluenceBound (Delta mu C_core N : ℝ) : ℝ :=
  9 * (Delta + 1) ^ 2 / (4 * Real.exp 1 * mu) * C_core * N

/-- Intensive core-norm remainder bound `(C_m / (m + 1)) |ω|^{m + 1} + (C_tail / 2) e^{-2 π T_*} ω^2`
for the Picard-regularized shift `Φ_{[m], T_*}(ω) = H_{reg, [m], T_*}(ω) - H_{[m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-shift-influence-bounds`). -/
def regularizedShiftCoreRemainder (C_m C_tail omega T_star : ℝ) (m : ℕ) : ℝ :=
  (C_m / ((m : ℝ) + 1)) * |omega| ^ (m + 1) +
    (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * omega ^ 2

/-- Single-site Pauli influence bound for the Picard-regularized shift `Φ_{[m], T_*}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-shift-influence-bounds`). -/
def regularizedShiftSiteInfluenceBound
    (Delta mu_pp C_m C_tail omega T_star N : ℝ) (m : ℕ) : ℝ :=
  coreSiteInfluenceBound Delta mu_pp (regularizedShiftCoreRemainder C_m C_tail omega T_star m) N

/-- Two-site Pauli correlation influence bound for the Picard-regularized shift `Φ_{[m], T_*}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-shift-influence-bounds`). -/
def regularizedShiftPairInfluenceBound
    (Delta mu_pp C_m C_tail omega T_star N : ℝ) (m : ℕ) : ℝ :=
  corePairInfluenceBound Delta mu_pp (regularizedShiftCoreRemainder C_m C_tail omega T_star m) N

/-! ## Section 2: Order-`(m + 1)` Forcing Suppression in the Anchored-Remainder Flow -/

/-- Right-hand side of the anchored-remainder operator-norm differential inequality
`K_1 N (|ω|^{m + 1} + e^{-π T_*} |ω|) + K_2 Σ_{site} + K_3 Σ_{pair} + (1 / 12) Q_{quad} + (4 / π^2) e^{-π T_*} δ_H Y_0`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-remainder-influence-flow-inequality`). -/
def anchoredRemainderFlowRHS
    (K1 K2 K3 N omega T_star Sigma_site Sigma_pair Q_quad delta_H Y0 : ℝ) (m : ℕ) : ℝ :=
  K1 * N * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) +
    K2 * Sigma_site + K3 * Sigma_pair + (1 / 12) * Q_quad +
    (4 / Real.pi ^ 2) * Real.exp (-Real.pi * T_star) * delta_H * Y0

/-! ## Section 3: Disjoint-Core Excitation Orthogonality and Dark Schur-Complement Shift -/

/-- Squared norm upper bound `e^{-2 μ} C_core^2 N` for `‖P_{bright} Z |0^N⟩‖^2` via disjoint-core
orthogonality (`general_graph_normal_form.tex`, Eq. `eq:disjoint-core-orthogonality-sqrt-n-bound`). -/
def darkBrightSingleStateSqBound (mu C_core N : ℝ) : ℝ :=
  Real.exp (-2 * mu) * C_core ^ 2 * N

/-- Operator-norm upper bound `√2 e^{-μ} C_core √N` for `‖P_{bright} Z P_{dark}‖`
(`general_graph_normal_form.tex`, Eq. `eq:disjoint-core-orthogonality-sqrt-n-bound`). -/
def darkBrightCouplingBound (mu C_core N : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (-mu) * C_core * Real.sqrt N

/-- Extensive dark-subspace Schur-complement shift upper bound
`(2 e^{-2 μ} C_core^2 / (2 T + (d_* / 4) N ω^2)) N`
(`general_graph_normal_form.tex`, Eq. `eq:dark-schur-complement-extensive-shift`). -/
def darkSchurShiftBound (mu C_core T d_star N omega : ℝ) : ℝ :=
  2 * Real.exp (-2 * mu) * C_core ^ 2 / (2 * T + d_star / 4 * N * omega ^ 2) * N

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InfluenceSchurDecoupling

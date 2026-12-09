import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
/-!
# Inverse-Filter Duhamel Conservation Law and Quadratic-Free Linear Transport — Model

This module defines the algebraic and analytical quantities for Proposition
`prop:inverse-filter-duhamel-conservation-and-linear-transport` of
`general_graph_normal_form.tex`
(lines 3375–3530):
1. Exact Dirichlet–Euler moments and first-moment exponential tail bound for the
   inverse-filter kernel `η(t)` (`inverseFilterMoment`, `inverseFilterFirstMomentTailBound`).
2. Quadratic-free inverse-filter covariant error right-hand side
   (`inverseFilterCovariantErrorRHS`).
3. Truncated and tail linear Duhamel transport bounds and full inverse-filter error
   transport bound (`truncatedLinearTransportBound`, `tailLinearTransportBound`,
   `fullInverseFilterTransportBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport

/-! ## Section 1: Exact Dirichlet–Euler Moments & Exponential Tail Bounds of `η(t)` -/

/-- Exact Dirichlet–Euler `r`-th absolute moment
`8 r! (1 - 2^{-(r + 2)}) ζ(r + 2) / π^{r + 2}` of the inverse-filter kernel `η(t)`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-kernel-exact-moments`). -/
def inverseFilterMoment (r : ℕ) (zetaVal : ℝ) : ℝ :=
  8 * (Nat.factorial r : ℝ) * (1 - (1 / 2 : ℝ) ^ (r + 2)) * zetaVal / Real.pi ^ (r + 2)

/-- Exponential tail upper bound
`8 (π T_* + 1) / (π^3 (1 - exp(-2 π T_*))) * exp(-π T_*)` for `2 ∫_{T_*}^∞ t η(t) dt`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-first-moment-tail-bound`). -/
def inverseFilterFirstMomentTailBound (T_star : ℝ) : ℝ :=
  8 * (Real.pi * T_star + 1) / (Real.pi ^ 3 * (1 - Real.exp (-2 * Real.pi * T_star))) *
    Real.exp (-Real.pi * T_star)

/-! ## Section 2: Exact Inverse-Filter Conservation Law & Quadratic-Free Linear Transport -/

/-- Right-hand side `-A_{H_{[m]}(ω)}^{-1}(R_{[m], ∞}(ω)) - T_{inv, ω}(ΔH_{[m]}(ω))` of the
quadratic-free inverse-filter transport equation
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-linear-duhamel-transport`). -/
def inverseFilterCovariantErrorRHS
    (invFilter_Hm_defect linearTransport_T_inv : ℝ) : ℝ :=
  -invFilter_Hm_defect - linearTransport_T_inv

/-! ## Section 3: Unconditional Single-Site Pauli Influence & Frobenius Bounds -/

/-- Truncated finite-horizon (`|t| ≤ T_*`) linear Duhamel transport bound
`(14 ζ(3) / π^3) (Δ + 1) exp(-μ'') ‖Z_{cov, [m]}‖_{core, μ''} Σ_{site}(W)`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
def truncatedLinearTransportBound
    (zeta3 Delta mu2 zCovNorm sigmaSite : ℝ) : ℝ :=
  (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) * zCovNorm * sigmaSite

/-- Exponential tail (`|t| > T_*`) linear Duhamel transport bound
`2 * inverseFilterFirstMomentTailBound T_* * ‖W‖ * ‖V_{[m]}(ω)‖`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
def tailLinearTransportBound (T_star wNorm vNorm : ℝ) : ℝ :=
  2 * inverseFilterFirstMomentTailBound T_star * wNorm * vNorm

/-- Combined full inverse-filter error transport bound
`R_inf_norm + truncatedLinearTransportBound + tailLinearTransportBound`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
def fullInverseFilterTransportBound
    (R_inf_norm zeta3 Delta mu2 zCovNorm sigmaSite T_star wNorm vNorm : ℝ) : ℝ :=
  R_inf_norm +
    truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite +
    tailLinearTransportBound T_star wNorm vNorm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport

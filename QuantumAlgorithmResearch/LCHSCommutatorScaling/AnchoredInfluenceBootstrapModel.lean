import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
/-!
# General `r`-Site Pauli Correlation Hierarchy and Anchored Influence Bootstrap — Model

This module defines the algebraic and analytical quantities for Proposition
`prop:characteristic-transport-and-anchored-influence-bootstrap` of
`general_graph_normal_form.tex`
(lines 3231–3374):
1. All-order `r`-site inclusive Pauli correlation hierarchy coefficients and upper bound
   (`rSiteHierarchyCoeff`, `rSiteNextShellCoupling`, `rSiteInclusiveHierarchyBound`).
2. Anchored two-to-one shell dominance bound, closed scalar Riccati right-hand side,
   bootstrap majorant profile and derivative, and dual-regime propagator bound
   (`anchoredTwoShellBound`, `anchoredRiccatiRHS`, `anchoredBootstrapMajorant`,
   `anchoredBootstrapMajorantDeriv`, `anchoredEndToEndPropagatorBound`).
3. Unconditional truncated-Duhamel generating-function bound
   (`truncatedDuhamelGeneratingBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap

open scoped BigOperators

/-! ## Section 1: All-Order `r`-Site Inclusive Pauli Correlation Hierarchy -/

/-- Hierarchy coefficient
`C_{r, j}(Δ, μ) = 2 j (3 / 2)^{r - j + 1} ((Δ + 1)^{r - j + 2} / (r - j + 1)!) ((r - j + 1) / (e μ))^{r - j + 1}`
for `1 ≤ j ≤ r` (`general_graph_normal_form.tex`, Eq. `eq:general-r-site-correlation-hierarchy`). -/
def rSiteHierarchyCoeff (Delta mu : ℝ) (r j : ℕ) : ℝ :=
  2 * (j : ℝ) * (3 / 2) ^ (r - j + 1) *
    ((Delta + 1) ^ (r - j + 2) / ((r - j + 1).factorial : ℝ)) *
    (((r - j + 1 : ℕ) : ℝ) / (Real.exp 1 * mu)) ^ (r - j + 1)

/-- `(r + 1)`-shell coupling coefficient `2 (r + 1) (Δ + 1) exp(-μ) ‖Z‖_{core, μ}`
(`general_graph_normal_form.tex`, Eq. `eq:general-r-site-correlation-hierarchy`). -/
def rSiteNextShellCoupling (Delta mu coreNormZ : ℝ) (r : ℕ) : ℝ :=
  2 * ((r : ℝ) + 1) * (Delta + 1) * Real.exp (-mu) * coreNormZ

/-- Full `r`-site inclusive Pauli correlation hierarchy upper bound
`∑_{j=1}^r C_{r, j}(Δ, μ) ‖Z‖_{core, μ} Σ_j^{inc}(W) + 2 (r + 1) (Δ + 1) exp(-μ) ‖Z‖_{core, μ} Σ_{r + 1}^{inc}(W)`
(`general_graph_normal_form.tex`, Eq. `eq:general-r-site-correlation-hierarchy`). -/
def rSiteInclusiveHierarchyBound
    (Delta mu coreNormZ : ℝ) (r : ℕ) (SigmaInc : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 r, rSiteHierarchyCoeff Delta mu r j * coreNormZ * SigmaInc j) +
    rSiteNextShellCoupling Delta mu coreNormZ r * SigmaInc (r + 1)

/-! ## Section 2: Anchored Two-to-One Shell Dominance & Closed Riccati Bootstrap -/

/-- Composite two-site inclusive influence upper bound
`κ_{pair} Υ_{1, anc} ‖δH‖ + C_{pair} N (|ω|^m + exp(-π T_*) |ω|)`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-two-to-one-shell-dominance`). -/
def anchoredTwoShellBound
    (kappa_pair Upsilon_1 deltaHNorm C_pair N omega T_star : ℝ) (m : ℕ) : ℝ :=
  kappa_pair * Upsilon_1 * deltaHNorm +
    C_pair * N * (|omega| ^ m + Real.exp (-Real.pi * T_star) * |omega|)

/-- Closed scalar Riccati right-hand side
`C_{boot, [m]} (|ω|^{m + 1} + exp(-π T_*) |ω|) + α_{boot, T_*} u_{anc} + β_{boot} u_{anc}^2`
(`general_graph_normal_form.tex`, Eq. `eq:closed-anchored-riccati-ode`). -/
def anchoredRiccatiRHS
    (C_boot alpha_boot beta_boot omega T_star u_anc : ℝ) (m : ℕ) : ℝ :=
  C_boot * (|omega| ^ (m + 1) + Real.exp (-Real.pi * T_star) * |omega|) +
    alpha_boot * u_anc + beta_boot * u_anc ^ 2

/-- Majorant profile `v(ω) = (4 C_{boot, [m]} / (m + 2)) |ω|^{m + 2}` for `u_{anc}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-bootstrap-end-to-end-bounds`). -/
def anchoredBootstrapMajorant (C_boot omega : ℝ) (m : ℕ) : ℝ :=
  (4 * C_boot / ((m : ℝ) + 2)) * |omega| ^ (m + 2)

/-- Derivative `v'(ω) = 4 C_{boot, [m]} |ω|^{m + 1}` of `anchoredBootstrapMajorant` for `ω ≥ 0`. -/
def anchoredBootstrapMajorantDeriv (C_boot omega : ℝ) (m : ℕ) : ℝ :=
  4 * C_boot * |omega| ^ (m + 1)

/-- Dual-regime end-to-end propagator bound
`min (K_{norm, [m]} N |ω|^{m + 1}) ((4 K_{norm, [m]} / d_*) |ω|^{m - 1})`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-bootstrap-end-to-end-bounds`). -/
def anchoredEndToEndPropagatorBound
    (K_norm d_star N omega : ℝ) (m : ℕ) : ℝ :=
  min (K_norm * N * |omega| ^ (m + 1)) ((4 * K_norm / d_star) * |omega| ^ (m - 1))

/-! ## Section 3: Unconditional Truncated-Duhamel Generating-Function Bound -/

/-- Unconditional truncated-Duhamel multi-site generating-function bound
`(1 + 2 θ) exp(-ν'') L_F ‖W‖_{core, ν} N`
(`general_graph_normal_form.tex`, Eq. `eq:truncated-duhamel-generating-function-bound`). -/
def truncatedDuhamelGeneratingBound
    (theta nu_pp L_F coreNormW N : ℝ) : ℝ :=
  (1 + 2 * theta) * Real.exp (-nu_pp) * L_F * coreNormW * N

end QuantumAlgorithmResearch.LCHSCommutatorScaling.AnchoredInfluenceBootstrap

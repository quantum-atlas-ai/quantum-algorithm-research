import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
/-!
# Intersecting-Cluster Cumulant Decomposition and Pauli Influence Generating Function — Model

This module defines the algebraic and spectral quantities for Proposition
`prop:paired-cluster-cumulant-and-influence-generating-function` of
`general_graph_normal_form.tex`
(lines 3067–3229):
1. Odd-order diagonal jet series (`oddJetSeries`).
2. Leading paired-cluster virtual-excitation rate bounds and higher-order resolvent remainder
   bound (`leadingVirtualRateLower`, `leadingVirtualRateUpper`, `leadingVirtualRateExtensiveUpper`,
   `pairedClusterRemainderBound`).
3. Exponentially weighted multi-site Pauli influence generating function, its logarithmic scale
   derivative, and its connected-core extensive bound (`pauliInfluenceGeneratingFn`,
   `pauliInfluenceScaleDeriv`, `coreGeneratingFunctionBound`).
4. Scale-differential and Cauchy–Ovsyannikov commutator generating bounds
   (`scaleDiffCommutatorBound`, `cauchyOvsyannikovGeneratingBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## Section 1: Bipartite Sublattice Parity Vanishing of Odd Diagonal Jets -/

/-- Sum of odd-order diagonal Taylor jets `∑_{j=1}^{⌊(m-1)/2⌋} ω^{2j+1} q_{2j+1}`
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-dark-exponent`). -/
def oddJetSeries (m : ℕ) (omega : ℝ) (qOdd : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 ((m - 1) / 2), omega ^ (2 * j + 1) * qOdd j

/-! ## Section 2: Paired-Cluster Cumulant Leading Shift & Two-Sided Coercivity Sandwich -/

/-- Coercive lower bound `‖H_{[m], bd}(ω)|0^N⟩‖^2 / (4 Δ T m)` for the leading paired-cluster
virtual-excitation shift `s_{lead, [m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:leading-schur-shift-coercive-lower-bound`). -/
def leadingVirtualRateLower (Delta T : ℝ) (m : ℕ) (hbdVecSq : ℝ) : ℝ :=
  hbdVecSq / (4 * Delta * T * (m : ℝ))

/-- Upper bound `‖H_{[m], bd}(ω)|0^N⟩‖^2 / (4 T)` for the leading paired-cluster
virtual-excitation shift `s_{lead, [m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:leading-schur-shift-coercive-lower-bound`). -/
def leadingVirtualRateUpper (T hbdVecSq : ℝ) : ℝ :=
  hbdVecSq / (4 * T)

/-- Extensive upper bound `(exp(-2 μ) C_core^2 / (4 T)) N` for `s_{lead, [m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:local-cluster-sum-leading-schur-shift`). -/
def leadingVirtualRateExtensiveUpper (mu T C_core : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-2 * mu) * C_core ^ 2 / (4 * T) * (N : ℝ)

/-- Higher-order resolvent remainder bound
`‖H_{[m], db}(ω)‖^2 ‖W_{[m], bb}(ω)‖ / (4 T (2 T + (d_* / 4) N ω^2))` for `|r_{Schur, [m]}(ω)|`
(`general_graph_normal_form.tex`, Eq. `eq:paired-cluster-cumulant-remainder-bound`). -/
def pairedClusterRemainderBound
    (T d_star omega hdbNorm wbbNorm : ℝ) (N : ℕ) : ℝ :=
  hdbNorm ^ 2 * wbbNorm / (4 * T * (2 * T + d_star / 4 * (N : ℝ) * omega ^ 2))

/-! ## Section 3: Exponentially Weighted Multi-Site Pauli Influence Generating Function -/

/-- Multi-site Pauli influence generating function `G_θ(W) = ∑_{r=1}^N θ^r Σ_r(W)`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-influence-generating-function`). -/
def pauliInfluenceGeneratingFn (N : ℕ) (theta : ℝ) (Sigma : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 N, theta ^ r * Sigma r

/-- Logarithmic scale derivative `θ ∂_θ G_θ(W) = ∑_{r=1}^N r θ^r Σ_r(W)`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-influence-generating-function`). -/
def pauliInfluenceScaleDeriv (N : ℕ) (theta : ℝ) (Sigma : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * theta ^ r * Sigma r

/-- Unconditional extensive bound `(1 + 2 θ) exp(-μ) C_core N` for `G_θ(Z)` on `B_μ`
(`general_graph_normal_form.tex`, Eq. `eq:core-operator-generating-function-bound`). -/
def coreGeneratingFunctionBound (mu theta C_core : ℝ) (N : ℕ) : ℝ :=
  (1 + 2 * theta) * Real.exp (-mu) * C_core * (N : ℝ)

/-! ## Section 4: Scale-Differential Commutator Inequality -/

/-- First-order scale-differential commutator bound
`2 exp(-μ) C_core (θ ∂_θ G_θ(W))`
(`general_graph_normal_form.tex`, Eq. `eq:cauchy-ovsyannikov-generating-function-inequality`). -/
def scaleDiffCommutatorBound
    (mu C_core : ℝ) (N : ℕ) (theta : ℝ) (Sigma : ℕ → ℝ) : ℝ :=
  2 * Real.exp (-mu) * C_core * pauliInfluenceScaleDeriv N theta Sigma

/-- Cauchy–Ovsyannikov scale bound
`(2 C_core / (e (μ - ln θ))) * (θ ∂_θ G_θ(W))` for `0 < θ < exp(μ)`
(`general_graph_normal_form.tex`, line 3163). -/
def cauchyOvsyannikovGeneratingBound
    (mu theta C_core : ℝ) (N : ℕ) (Sigma : ℕ → ℝ) : ℝ :=
  (2 * C_core / (Real.exp 1 * (mu - Real.log theta))) *
    pauliInfluenceScaleDeriv N theta Sigma

end QuantumAlgorithmResearch.LCHSCommutatorScaling

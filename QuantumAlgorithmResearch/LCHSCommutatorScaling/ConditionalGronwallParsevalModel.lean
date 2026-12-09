import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
/-!
# Conditional Riccati–Grönwall Closure and Unconditional Pauli–Parseval Frobenius Identity — Model

This module defines the `N`-independent Riccati–Grönwall linear coefficient and differential
inequality right-hand side (`riccatiGronwallAlpha`, `riccatiGronwallRHS`), the bootstrap
comparison profile and extensive generator/Gram bounds (`gronwallMajorantProfile`,
`gronwallMajorantDeriv`, `extensiveGronwallGeneratorBound`), the finite-set Pauli support-overlap
quadratic form (`siteOverlapSq`, `pauliSupportWeightedSum`), and the connected-core normalized
Frobenius commutator sum and bound (`coreFrobeniusCommutatorSum`, `coreFrobeniusCommutatorBound`)
from Proposition `prop:conditional-gronwall-and-pauli-parseval` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval

open scoped BigOperators

/-! ## Section 1: Relative Connected-Core Commutator Modulus & Riccati–Grönwall RHS -/

/-- Effective linear growth coefficient `α_{T_*} = α_0 + C_{tail, 1} exp(-2 π T_*)`
(`general_graph_normal_form.tex`, lines 1912–1917). -/
def riccatiGronwallAlpha (alpha_0 C_tail1 T_star : ℝ) : ℝ :=
  alpha_0 + C_tail1 * Real.exp (-2 * Real.pi * T_star)

/-- Right-hand side `C_m |ω|^m + α_{T_*} u + β_0 u^2` of the rescaled extensive
Riccati–Grönwall differential inequality (`general_graph_normal_form.tex`,
Eq. `eq:riccati-gronwall-differential-inequality`). -/
def riccatiGronwallRHS (C_m ω alpha_T beta_0 u : ℝ) (m : ℕ) : ℝ :=
  C_m * |ω| ^ m + alpha_T * u + beta_0 * u ^ 2

/-! ## Section 2: Riccati–Grönwall Bootstrap Comparison Profile & Extensive Bounds -/

/-- Bootstrap comparison majorant profile `v(C_m, m, ω) = (2 C_m / (m + 1)) ω^{m + 1}`
(`general_graph_normal_form.tex`, Eq. `eq:conditional-gronwall-generator-and-gram-bounds`). -/
def gronwallMajorantProfile (C_m ω : ℝ) (m : ℕ) : ℝ :=
  (2 * C_m / ((m : ℝ) + 1)) * ω ^ (m + 1)

/-- Derivative `v'(C_m, m, ω) = 2 C_m ω^m` of `gronwallMajorantProfile C_m ω m`. -/
def gronwallMajorantDeriv (C_m ω : ℝ) (m : ℕ) : ℝ :=
  2 * C_m * ω ^ m

/-- Extensive generator and Gram operator-norm bound `(2 C_m / (m + 1)) N |ω|^{m + 1}`
(`general_graph_normal_form.tex`, Eq. `eq:conditional-gronwall-generator-and-gram-bounds`). -/
def extensiveGronwallGeneratorBound (C_m ω : ℝ) (m N : ℕ) : ℝ :=
  (2 * C_m / ((m : ℝ) + 1)) * (N : ℝ) * |ω| ^ (m + 1)

/-! ## Section 3: Unconditional Pauli–Parseval Support-Overlap Identity -/

/-- Single-site Pauli support-overlap squared HS norm
`‖Π_{{v}}(W)‖_{HS}^2 = ∑_{P ∈ P_set : v ∈ supp(P)} w(P)`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-parseval-support-identity`). -/
def siteOverlapSq {ι V_idx : Type*} [DecidableEq V_idx]
    (P_set : Finset ι) (supp : ι → Finset V_idx) (w : ι → ℝ) (v : V_idx) : ℝ :=
  ∑ P ∈ P_set.filter (fun P => v ∈ supp P), w P

/-- Support-size-weighted Pauli Parseval sum `∑_{P ∈ P_set} |supp(P)| w(P)`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-parseval-support-identity`). -/
def pauliSupportWeightedSum {ι V_idx : Type*}
    (P_set : Finset ι) (supp : ι → Finset V_idx) (w : ι → ℝ) : ℝ :=
  ∑ P ∈ P_set, ((supp P).card : ℝ) * w P

/-! ## Section 4: Unconditional Connected-Core Normalized Frobenius Commutator Bound -/

/-- Weighted connected-core Frobenius commutator upper sum
`∑_{Q ∈ cores} coreWeight(Q) * (2 * ∑_{v ∈ suppCore(Q)} p(v))`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-frobenius-commutator-bound`). -/
def coreFrobeniusCommutatorSum {CoreIdx V_idx : Type*}
    (cores : Finset CoreIdx) (suppCore : CoreIdx → Finset V_idx)
    (coreWeight : CoreIdx → ℝ) (p : V_idx → ℝ) : ℝ :=
  ∑ Q ∈ cores, coreWeight Q * (2 * ∑ v ∈ suppCore Q, p v)

/-- Connected-core Frobenius commutator upper bound
`2 (Δ + 1) exp(-μ) coreNormZ * (∑_{v ∈ V} p(v))`
(`general_graph_normal_form.tex`, Eq. `eq:pauli-frobenius-commutator-bound`). -/
def coreFrobeniusCommutatorBound {V_idx : Type*}
    (V : Finset V_idx) (Δ μ coreNormZ : ℝ) (p : V_idx → ℝ) : ℝ :=
  2 * (Δ + 1) * Real.exp (-μ) * coreNormZ * (∑ v ∈ V, p v)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.ConditionalGronwallParseval

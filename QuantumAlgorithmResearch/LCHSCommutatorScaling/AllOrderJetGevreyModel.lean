import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
/-!
# All-Order Connected-Core Support, Gevrey-1 Jet Bounds, and Optimal Truncation — Model

This module defines the first-order Bernoulli derivative-kernel higher-moment expressions
(`bernoulliDerivMoment`, `bernoulliDerivMomentUpper`, `bernoulliTailMomentUpper`),
the Gevrey-1 combinatorial factorial-power quantities (`gevreyFactorialPowerLHS`,
`gevreyFactorialPowerRHS`), the unweighted and `μ`-weighted Gevrey-1 core-norm majorants
(`gevreyUnweightedCoreBound`, `gevreyWeightedCoreBound`, `gevreyGlobalNormBound`),
and the arbitrary-order and Nekhoroshev-optimal Picard defect bounds
(`orderKPicardDefectCoreBound`, `optimalPicardDefectCoreBound`, `optimalPicardDefectGlobalBound`)
from Proposition `prop:all-order-jet-gevrey-and-optimal-truncation` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey

/-! ## Section 1: First-Order Bernoulli Derivative-Kernel Higher-Moment Bounds -/

/-- Exact moment expression `2 (r + 1) ζ(r + 2) / (2 π)^{r + 2}` for
`2 ∫_0^∞ κ_1(t) (t^r / r!) dt` (`general_graph_normal_form.tex`,
Eq. `eq:bernoulli-kernel-moment-and-tail-bounds`). -/
def bernoulliDerivMoment (r : ℕ) (zeta_r_plus_2 : ℝ) : ℝ :=
  2 * ((r : ℝ) + 1) * zeta_r_plus_2 / (2 * Real.pi) ^ (r + 2)

/-- Elementary upper bound `(r + 1) / (12 (2 π)^r)` for `bernoulliDerivMoment r ζ(r + 2)`
(`general_graph_normal_form.tex`, Eq. `eq:bernoulli-kernel-moment-and-tail-bounds`). -/
def bernoulliDerivMomentUpper (r : ℕ) : ℝ :=
  ((r : ℝ) + 1) / (12 * (2 * Real.pi) ^ r)

/-- Exponentially small tail moment upper bound `(2 / π^{r + 2}) exp(-π T_*)` for
`2 ∫_{T_*}^∞ κ(t) (t^r / r!) dt` (`general_graph_normal_form.tex`,
Eq. `eq:bernoulli-kernel-moment-and-tail-bounds`). -/
def bernoulliTailMomentUpper (r : ℕ) (T_star : ℝ) : ℝ :=
  (2 / Real.pi ^ (r + 2)) * Real.exp (-Real.pi * T_star)

/-! ## Section 2: Gevrey-1 Combinatorial Factorial-Power Quantities -/

/-- Left-hand side `k^r * (k - 2 r)!` of the Gevrey-1 Dyson factorial-power inequality
(`general_graph_normal_form.tex`, line 1406). -/
def gevreyFactorialPowerLHS (k r : ℕ) : ℕ :=
  k ^ r * (k - 2 * r).factorial

/-- Right-hand side `2^r * (k - 1)!` of the Gevrey-1 Dyson factorial-power inequality
(`general_graph_normal_form.tex`, line 1406). -/
def gevreyFactorialPowerRHS (k r : ℕ) : ℕ :=
  2 ^ r * (k - 1).factorial

/-! ## Section 3: Connected-Core Banach-Scale Translation & Gevrey-1 Majorants -/

/-- Unweighted (`μ = 0`) Gevrey-1 core-norm bound `A B^{k - 1} (k - 1)!` for `Q_k`
(`general_graph_normal_form.tex`, Eq. `eq:all-order-gevrey-jet-bound`). -/
def gevreyUnweightedCoreBound (A B : ℝ) (k : ℕ) : ℝ :=
  A * B ^ (k - 1) * ((k - 1).factorial : ℝ)

/-- Weighted (`μ ≥ 0`) Gevrey-1 core-norm bound `A (B exp(μ))^k k!` for `Q_k`
(`general_graph_normal_form.tex`, Eq. `eq:all-order-gevrey-jet-bound`). -/
def gevreyWeightedCoreBound (A B μ : ℝ) (k : ℕ) : ℝ :=
  A * (B * Real.exp μ) ^ k * (k.factorial : ℝ)

/-- Extensive global operator-norm bound `exp(-μ) * coreNormMu * N` for `Q_k`
(`general_graph_normal_form.tex`, Eq. `eq:all-order-gevrey-jet-bound`). -/
def gevreyGlobalNormBound (μ coreNormMu : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-μ) * coreNormMu * (N : ℝ)

/-! ## Section 4: Order-`K` Picard Defect & Optimal Nekhoroshev Truncation -/

/-- Order-`K` finite-horizon Picard defect core-norm bound
`C_1 exp(-π T_*) |ω| + C_2 (2 B exp(μ) K |ω|)^K`
(`general_graph_normal_form.tex`, Eq. `eq:arbitrary-order-picard-defect-bound`). -/
def orderKPicardDefectCoreBound (C_1 C_2 B μ T_star ω : ℝ) (K : ℕ) : ℝ :=
  C_1 * Real.exp (-Real.pi * T_star) * |ω| +
    C_2 * (2 * B * Real.exp μ * (K : ℝ) * |ω|) ^ K

/-- Nekhoroshev-optimal exponentially small core-norm Picard defect bound
`C_opt exp(-c_exp / |ω|)`
(`general_graph_normal_form.tex`, Eq. `eq:exponentially-small-optimal-picard-defect`). -/
def optimalPicardDefectCoreBound (C_opt c_exp ω : ℝ) : ℝ :=
  C_opt * Real.exp (-c_exp / |ω|)

/-- Nekhoroshev-optimal extensive global operator-norm Picard defect bound
`C_opt N exp(-c_exp / |ω|)`
(`general_graph_normal_form.tex`, Eq. `eq:exponentially-small-optimal-picard-defect`). -/
def optimalPicardDefectGlobalBound (C_opt c_exp ω : ℝ) (N : ℕ) : ℝ :=
  C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey

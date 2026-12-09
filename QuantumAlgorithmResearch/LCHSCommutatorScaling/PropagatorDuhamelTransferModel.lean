import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
/-!
# Truncated Normal-Form Semigroup Positivity, Contractive Duhamel Transfer, and Inverse Filter — Model

This module defines the truncated normal-form scalar coercivity lower bound and floor
(`truncatedNormalFormLower`, `truncatedCoercivityFloor`, `truncatedSemigroupFactor`),
the contractive two-sided Duhamel damping factor and propagator defect bound
(`duhamelDampingFactor`, `duhamelPropagatorDefectBound`), and the Mittag-Leffler partial-fraction
terms and inverse-filter kernel `η(t)` (`mittagLefflerTerm`, `inverseFilterCothRatio`,
`inverseFilterKernelEta`) from Proposition `prop:normal-form-propagator-duhamel-transfer` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer

/-! ## Section 1: Unconditional Positivity & `N`-Independent Coercivity Window -/

/-- Scalar lower bound `((d_* / 2) ω^2 - M_tail |ω|^3) N + 2 T D_val` for `H_{[m]}(ω)`
combining the quadratic coercivity `2 T D + (d_* / 2) N ω^2` with the higher-order tail
`M_tail N |ω|^3` (`general_graph_normal_form.tex`, Eq. `eq:truncated-normal-form-coercivity-and-semigroup`). -/
def truncatedNormalFormLower (d_star M_tail : ℝ) (N : ℕ) (ω D_val T : ℝ) : ℝ :=
  ((d_star / 2) * ω ^ 2 - M_tail * |ω| ^ 3) * (N : ℝ) + 2 * T * D_val

/-- Guaranteed coercivity floor `(d_* / 4) N ω^2` on the `N`-independent window
`M_tail |ω| ≤ d_* / 4` (`general_graph_normal_form.tex`,
Eq. `eq:truncated-normal-form-coercivity-and-semigroup`). -/
def truncatedCoercivityFloor (d_star : ℝ) (N : ℕ) (ω : ℝ) : ℝ :=
  (d_star / 4) * (N : ℝ) * ω ^ 2

/-- Semigroup contraction factor `exp(-u * (d_* / 4) N ω^2)` for `e^{-u H_{[m]}(ω)}`
(`general_graph_normal_form.tex`, line 1519). -/
def truncatedSemigroupFactor (u d_star : ℝ) (N : ℕ) (ω : ℝ) : ℝ :=
  Real.exp (-u * truncatedCoercivityFloor d_star N ω)

/-! ## Section 2: Contractive Two-Sided Duhamel Propagator Transfer -/

/-- Two-sided Duhamel damping factor `(1 - exp(-γ)) / γ` for `γ ≠ 0` and `1` at `γ = 0`
(`general_graph_normal_form.tex`, Eq. `eq:contractive-duhamel-transfer-bound`). -/
def duhamelDampingFactor (γ : ℝ) : ℝ :=
  if γ = 0 then 1 else (1 - Real.exp (-γ)) / γ

/-- Propagator and survival transfer defect bound `duhamelDampingFactor γ * deltaH`
(`general_graph_normal_form.tex`, Eq. `eq:contractive-duhamel-transfer-bound`). -/
def duhamelPropagatorDefectBound (γ deltaH : ℝ) : ℝ :=
  duhamelDampingFactor γ * deltaH

/-! ## Section 3: Unit-Mass Inverse Filter `A_H^{-1}` & Source Defect Identity -/

/-- `n`-th Mittag-Leffler partial-fraction term `8 / (x^2 + ((2 n + 1) π)^2)` of
`tanh(x / 2) / (x / 2) = 1 / a(x)` (`general_graph_normal_form.tex`, line 1645). -/
def mittagLefflerTerm (n : ℕ) (x : ℝ) : ℝ :=
  8 / (x ^ 2 + ((2 * (n : ℝ) + 1) * Real.pi) ^ 2)

/-- Argument `(1 + exp(-π |t|)) / (1 - exp(-π |t|))` inside the logarithm of the inverse-filter
kernel `η(t)` (`general_graph_normal_form.tex`, Eq. `eq:forward-coth-operator-and-inverse-filter`). -/
def inverseFilterCothRatio (t : ℝ) : ℝ :=
  (1 + Real.exp (-Real.pi * |t|)) / (1 - Real.exp (-Real.pi * |t|))

/-- Inverse-filter time kernel `η(t) = (2 / π) log((1 + exp(-π |t|)) / (1 - exp(-π |t|)))`
(`general_graph_normal_form.tex`, Eq. `eq:forward-coth-operator-and-inverse-filter`). -/
def inverseFilterKernelEta (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.log (inverseFilterCothRatio t)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer

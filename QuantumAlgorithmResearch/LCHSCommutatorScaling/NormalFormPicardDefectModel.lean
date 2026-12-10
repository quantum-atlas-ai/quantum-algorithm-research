import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
/-!
# Finite-Horizon Flow Residual and Truncated Normal-Form Picard Defect — Model

This module defines the truncated normal-form derivatives (`truncatedNormalFormDeriv2`,
`truncatedNormalFormDeriv3`), the full-line flow jet and Picard residuals
(`fullLineFlowJet2`, `fullLinePicardResidual2`, `fullLinePicardResidual3`),
the Cauchy analytic Taylor remainder partial sum and closed-form majorant
(`cauchyTailPartialSum`, `cauchyTailBound`), and the finite-horizon Picard defect
core-norm and extensive global operator-norm bounds (`picardDefectCoreBound`,
`picardDefectGlobalBound`) from Proposition `prop:normal-form-picard-defect` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect

open scoped BigOperators

/-! ## Section 1: Exact Jet Cancellation of the Full-Line Rotated Residual -/

/-- Derivative `∂_ω H_{[2]}(ω) = 2 ω Q_2` of the quadratic truncated normal form
(`general_graph_normal_form.tex`, line 986). -/
def truncatedNormalFormDeriv2 (ω Q2 : ℝ) : ℝ :=
  2 * ω * Q2

/-- Derivative `∂_ω H_{[3]}(ω) = 2 ω Q_2 + 3 ω^2 Q_3` of the cubic truncated normal form
(`general_graph_normal_form.tex`, line 987). -/
def truncatedNormalFormDeriv3 (ω Q2 Q3 : ℝ) : ℝ :=
  2 * ω * Q2 + 3 * ω ^ 2 * Q3

/-- Full-line rotated right-logarithmic flow jet expansion
`2 ω Q_2 + 3 ω^2 Q_3 + rem3` (`general_graph_normal_form.tex`, lines 1018–1025). -/
def fullLineFlowJet2 (ω Q2 Q3 rem3 : ℝ) : ℝ :=
  2 * ω * Q2 + 3 * ω ^ 2 * Q3 + rem3

/-- Full-line Picard residual `R_{[2], ∞}(ω) = ∂_ω H_{[2]}(ω) - F̃_∞(ω, H_{[2]}(ω))`
(`general_graph_normal_form.tex`, Eq. `eq:full-line-picard-jet-cancellation`). -/
def fullLinePicardResidual2 (ω Q2 Q3 rem3 : ℝ) : ℝ :=
  truncatedNormalFormDeriv2 ω Q2 - fullLineFlowJet2 ω Q2 Q3 rem3

/-- Full-line Picard residual `R_{[3], ∞}(ω) = ∂_ω H_{[3]}(ω) - F̃_∞(ω, H_{[3]}(ω))`
(`general_graph_normal_form.tex`, Eq. `eq:full-line-picard-jet-cancellation`). -/
def fullLinePicardResidual3 (ω Q2 Q3 rem3 : ℝ) : ℝ :=
  truncatedNormalFormDeriv3 ω Q2 Q3 - fullLineFlowJet2 ω Q2 Q3 rem3

/-! ## Section 2: Cauchy Analytic Taylor Remainder Bound in the Banach Scale -/

/-- Partial Cauchy majorant tail `∑_{k=0}^K M_* (u / ω_*)^{m + k}` for an analytic function
bounded by `M_*` on the disk of radius `ω_*` with vanishing Taylor jet up to order `m - 1`
(`general_graph_normal_form.tex`, lines 1131–1136). -/
def cauchyTailPartialSum (M_star ω_star u : ℝ) (m K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), M_star * (u / ω_star) ^ (m + k)

/-- Closed-form Cauchy Taylor remainder bound `(M_* / (ω_*^m (1 - u / ω_*))) * u^m`
(`general_graph_normal_form.tex`, line 1134). -/
def cauchyTailBound (M_star ω_star u : ℝ) (m : ℕ) : ℝ :=
  (M_star / (ω_star ^ m * (1 - u / ω_star))) * u ^ m

/-! ## Section 3: Finite-Horizon Picard Defect Core-Norm & Extensive Global Norm Bounds -/

/-- Intensive core-norm bound `C_m |ω|^m + C_tail exp(-2 π T_*) |ω|` for the finite-horizon
Picard flow defect `R_{[m], T_*}(ω)` in `B_{μ''}`
(`general_graph_normal_form.tex`, Eq. `eq:banach-scale-picard-defect-bounds`). -/
def picardDefectCoreBound (m : ℕ) (C_m C_tail T_star ω : ℝ) : ℝ :=
  C_m * |ω| ^ m + C_tail * Real.exp (-2 * Real.pi * T_star) * |ω|

/-- Extensive global operator-norm bound `exp(-1) * picardDefectCoreBound m C_m C_tail T_* ω * N`
for the finite-horizon Picard flow defect `R_{[m], T_*}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:extensive-picard-defect-bounds`). -/
def picardDefectGlobalBound (m : ℕ) (C_m C_tail T_star ω : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-1) * picardDefectCoreBound m C_m C_tail T_star ω * (N : ℝ)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect

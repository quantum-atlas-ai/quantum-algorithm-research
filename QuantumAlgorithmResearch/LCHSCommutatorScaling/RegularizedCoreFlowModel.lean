import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
/-!
# Scale-Lipschitz Finite-Horizon Flow and Picard-Regularized Core Trajectory — Model

This module defines the compactly supported positive first-order derivative kernel
`κ_{1, loc, T_*}(t)` (`compactLocalDerivKernel`), the scale-Lipschitz factors and bounds
for the local filter and finite-horizon flow map (`localFilterScaleLipschitzFactor`,
`localFilterDiffBound`, `flowScaleLipschitzBound`), the Picard-regularized connected-core
trajectory remainder and suppressed Picard residual bounds (`regularizedTrajectoryCoreRemainder`,
`regularizedTrajectoryGlobalRemainder`, `regularizedTrajectoryPicardDefectBound`), and the
anchored normal-form tail defect bound (`anchoredTailDefectGlobalBound`) from Proposition
`prop:regularized-core-flow-fixed-point` of
`general_graph_normal_form.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow

/-! ## Section 1: Compactly Supported Positive Derivative Kernel `κ_{1, loc, T_*}(t)` -/

/-- Compactly supported first-order derivative kernel
`κ_{1, loc, T_*}(t) = |t| / (exp(2 π |t|) - 1) - (t^2 / T_*) / (exp(2 π T_*) - 1)` on `|t| ≤ T_*`
(`general_graph_normal_form.tex`, Eq. `eq:compact-positive-derivative-kernel`). -/
def compactLocalDerivKernel (T_star t : ℝ) : ℝ :=
  |t| / (Real.exp (2 * Real.pi * |t|) - 1) -
    (t ^ 2 / T_star) / (Real.exp (2 * Real.pi * T_star) - 1)

/-! ## Section 2: Scale-Lipschitz Bounds for `B_{2TL + W}^{loc, T_*}` and `F̃_{T_*}` -/

/-- Scale-Lipschitz factor `4 (Δ + 1) T_* / (e (μ - μ'))` for the local filter
`B_{2TL + W}^{loc, T_*}` (`general_graph_normal_form.tex`,
Eq. `eq:scale-lipschitz-filter-and-flow-bound`). -/
def localFilterScaleLipschitzFactor (Δ : ℕ) (T_star μ μ_prime : ℝ) : ℝ :=
  4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime))

/-- Local filter difference bound
`localFilterScaleLipschitzFactor Δ T_* μ μ' * x_μ * diffW`
(`general_graph_normal_form.tex`, Eq. `eq:scale-lipschitz-filter-and-flow-bound`). -/
def localFilterDiffBound (Δ : ℕ) (T_star μ μ_prime x_μ diffW : ℝ) : ℝ :=
  localFilterScaleLipschitzFactor Δ T_star μ μ_prime * x_μ * diffW

/-- Finite-horizon flow scale-Lipschitz bound `L_F * diffW`
(`general_graph_normal_form.tex`, Eq. `eq:scale-lipschitz-filter-and-flow-bound`). -/
def flowScaleLipschitzBound (L_F diffW : ℝ) : ℝ :=
  L_F * diffW

/-! ## Section 3: Picard-Regularized Connected-Core Trajectory `H_{reg, [m], T_*}(ω)` -/

/-- Intensive core-norm remainder bound
`(C_m / (m + 1)) |ω|^{m + 1} + (C_tail / 2) exp(-2 π T_*) ω^2` for
`H_{reg, [m], T_*}(ω) - H_{[m]}(ω)` in `B_{μ''}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-trajectory-core-and-operator-bounds`). -/
def regularizedTrajectoryCoreRemainder (C_m C_tail ω T_star : ℝ) (m : ℕ) : ℝ :=
  (C_m / ((m : ℝ) + 1)) * |ω| ^ (m + 1) +
    (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * ω ^ 2

/-- Extensive global operator-norm remainder bound
`exp(-1) * regularizedTrajectoryCoreRemainder C_m C_tail ω T_* m * N` for
`H_{reg, [m], T_*}(ω) - H_{[m]}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-trajectory-core-and-operator-bounds`). -/
def regularizedTrajectoryGlobalRemainder (C_m C_tail ω T_star : ℝ) (m N : ℕ) : ℝ :=
  Real.exp (-1) * regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m * (N : ℝ)

/-- Suppressed Picard residual bound `L_F * regularizedTrajectoryCoreRemainder C_m C_tail ω T_* m`
for `H_{reg, [m], T_*}(ω)` in `B_{μ'''}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-trajectory-picard-defect`). -/
def regularizedTrajectoryPicardDefectBound (L_F C_m C_tail ω T_star : ℝ) (m : ℕ) : ℝ :=
  flowScaleLipschitzBound L_F (regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m)

/-! ## Section 4: Generator Remainder Decomposition & Anchored Tail Defect Bound -/

/-- Unconditional global operator-norm bound
`min (exp(-1) C_{tail, m} N exp(-2 π T_*) |ω|) ((8 exp(-2 π T_*) / (1 - exp(-2 π T_*))) C_sup)`
for the anchored normal-form tail defect `E_{tail, [m], T_*}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:anchored-normal-form-tail-defect-bounds`). -/
def anchoredTailDefectGlobalBound (C_tail_m C_sup ω T_star : ℝ) (N : ℕ) : ℝ :=
  min
    (Real.exp (-1) * C_tail_m * (N : ℝ) * Real.exp (-2 * Real.pi * T_star) * |ω|)
    ((8 * Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star))) * C_sup)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow

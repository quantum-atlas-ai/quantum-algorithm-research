import Mathlib.Data.Real.Sqrt
/-!
# Output-Window Scaling, Averaged Coercivity, and Volterra Observability Transfer Model

This module defines the quantities for:
1. **Cubic Coloring Survival & Shrinking-Time Certificate Window**
   (Lemma `lem:cubic-coloring-survival` and Theorem `thm:critical-time-certificate-benchmark`),
2. **Averaged Dissipator Coercivity, Volterra Observability Transfer, and All-Graph Coarse Decay**
   (Proposition `prop:averaged-dissipator-coercivity`, Lemma `lem:volterra-observability-transfer`,
   and Corollary `cor:all-graph-coarse-decay`), and
3. **Generic Observability Quadratic-Loss Optimality & Positive-Edge Nonmonotonicity**
   (Propositions `prop:generic-observability-quadratic-loss` and
   `prop:positive-edge-norm-nonmonotonicity`)
from `output_window_scaling.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

/-! ## Section 1: Cubic Coloring Survival & Shrinking-Time Certificate Window -/

/-- Unnormalized cut-energy upper bound `E_D(t) ≤ 2 Δ² Λ t²` along the coloring evolution
(`output_window_scaling.tex`, line 36). -/
def cubicColoringEnergyBound (Δ Λ t : ℝ) : ℝ :=
  2 * Δ ^ 2 * Λ * t ^ 2

/-- Cubic coloring survival lower bound `1 - (8 / 3) Δ² Λ T³`
(`output_window_scaling.tex`, Lemma `lem:cubic-coloring-survival`,
Eq. `eq:cubic-coloring-survival`). -/
def cubicColoringSurvivalLowerBound (Δ Λ T : ℝ) : ℝ :=
  1 - (8 / 3) * Δ ^ 2 * Λ * T ^ 3

/-! ## Section 2: Averaged Dissipator Coercivity & Volterra Observability Transfer -/

/-- Averaged dissipator coercivity lower bound `α = (N - 2) ω² T³ / (8 (Δ - 1))`
(`output_window_scaling.tex`, Proposition `prop:averaged-dissipator-coercivity`,
Eq. `eq:averaged-dissipator-coercivity`). -/
def averagedDissipatorCoercivityAlpha (N : ℕ) (Δ ω T : ℝ) : ℝ :=
  ((N : ℝ) - 2) * ω ^ 2 * T ^ 3 / (8 * (Δ - 1))

/-- Volterra observability transfer denominator `1 + M T + (M T)² / 2`
(`output_window_scaling.tex`, Lemma `lem:volterra-observability-transfer`,
Eq. `eq:volterra-observability-transfer`). -/
def volterraTransferFactor (M T : ℝ) : ℝ :=
  1 + M * T + (M * T) ^ 2 / 2

/-- Volterra trajectory squared-norm upper bound `1 - 2 α / (1 + M T + (M T)² / 2)`
(`output_window_scaling.tex`, Eq. `eq:volterra-observability-transfer`). -/
def volterraNormSqUpperBound (α M T : ℝ) : ℝ :=
  1 - 2 * α / volterraTransferFactor M T

/-- All-graph coarse decay upper bound
`1 - (N - 2) ω² T³ / (4 (Δ - 1) (1 + 2 E T + 2 E² T²))`
(`output_window_scaling.tex`, Corollary `cor:all-graph-coarse-decay`,
Eq. `eq:all-graph-coarse-decay`). -/
def allGraphCoarseDecayUpperBound (N : ℕ) (Δ E ω T : ℝ) : ℝ :=
  1 - ((N : ℝ) - 2) * ω ^ 2 * T ^ 3 /
    (4 * (Δ - 1) * (1 + 2 * E * T + 2 * E ^ 2 * T ^ 2))

/-- Unit-time subtracted fraction `(N - 2) ω² / (4 (Δ - 1) (1 + 2 E + 2 E²))` at `T = 1`
(`output_window_scaling.tex`, lines 405–406 and 422–425). -/
def allGraphUnitTimeSubtractedFraction (N : ℕ) (Δ E ω : ℝ) : ℝ :=
  ((N : ℝ) - 2) * ω ^ 2 / (4 * (Δ - 1) * (1 + 2 * E + 2 * E ^ 2))

/-- Lower bound `ω² / (12 (Δ - 1) (Δ + 1)² N)` on the unit-time subtracted fraction
(`output_window_scaling.tex`, lines 411–412 and 422–425). -/
def allGraphUnitTimeLowerFraction (N : ℕ) (Δ ω : ℝ) : ℝ :=
  ω ^ 2 / (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ))

/-! ## Section 3: Generic Observability Quadratic-Loss & Positive-Edge Nonmonotonicity -/

/-- Dominant eigenvalue `λ_-(M, h) = (-M + √(M² - 4 h²)) / 2` of the two-level witness
generator `-L - i H` in Proposition `prop:generic-observability-quadratic-loss`
(`output_window_scaling.tex`, line 449). -/
def genericObservabilityLambdaMinus (M h : ℝ) : ℝ :=
  (-M + Real.sqrt (M ^ 2 - 4 * h ^ 2)) / 2

/-- Averaged dissipator constant `α = M / 2` of the two-level witness
(`output_window_scaling.tex`, line 446). -/
def genericObservabilityAlpha (M : ℝ) : ℝ :=
  M / 2

/-- Second-order Schur decay coefficient `Θ_{P_3}(d₂, d₄) = 2 d₂ + d₄` of the 3-vertex path
(`output_window_scaling.tex`, line 482). -/
def pathThetaP3 (d_2 d_4 : ℝ) : ℝ :=
  2 * d_2 + d_4

/-- Second-order Schur decay coefficient `Θ_{P_6}(d₂, d₄) = 2 d₂ + 4 d₄` of the 6-vertex path
(`output_window_scaling.tex`, line 483). -/
def pathThetaP6 (d_2 d_4 : ℝ) : ℝ :=
  2 * d_2 + 4 * d_4

end QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

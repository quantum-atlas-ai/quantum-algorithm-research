import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
/-!
# Global Bit-Flip Parity Diagonalization, Dark Survival Transfer, and Edge-Correlation Dressing — Model

This module defines the algebraic and spectral quantities for Proposition
`prop:dark-survival-and-pauli-correlation-transfer` of
`general_graph_normal_form.tex`
(lines 2881–3067):
1. High-order geometric parity-splitting bound for the dark Schur complement
   (`schurParitySplittingBound`).
2. End-to-end dark survival probability transfer bounds against the diagonal dark block and
   the dark Schur complement (`endToEndSurvivalTransferDD`, `endToEndSurvivalTransferSchur`).
3. First-order Duhamel bright-subspace leakage kernel and bound (`brightLeakageKernel`,
   `brightLeakageBound`) and two-point `Z_u Z_v` cut-edge frustration dressing bounds
   (`cutDressingCoeff`, `normalizedCutDressingBound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation

/-! ## Section 1: Global Bit-Flip Parity Diagonalization & Geometric Parity-Splitting Bound -/

/-- High-order geometric parity-splitting bound
`(2 ‖H_{db}‖^2 / (2 T + (d_* / 4) N ω^2)) * (‖W_{bb}‖ / (4 T))^{r_*}` for
`|⟨ψ_+| S_{dark, [m]}(ω) |ψ_+⟩ - ⟨ψ_-| S_{dark, [m]}(ω) |ψ_-⟩|`
(`general_graph_normal_form.tex`, Eq. `eq:schur-parity-splitting-geometric-bound`). -/
def schurParitySplittingBound
    (T dStar N ω normHdb normWbb : ℝ) (rStar : ℕ) : ℝ :=
  (2 * normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2)) * (normWbb / (4 * T)) ^ rStar

/-! ## Section 2: Peierls–Bogoliubov Dark Survival Ordering & End-to-End Survival Transfer -/

/-- End-to-end dark survival transfer bound against the diagonal dark block `τ_{dd, [m]}(ω; ψ)`
(`general_graph_normal_form.tex`, Eq. `eq:end-to-end-dark-survival-transfer`). -/
def endToEndSurvivalTransferDD
    (T dStar N ω normDeltaH normHdb : ℝ) : ℝ :=
  ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH +
    ((2 * T - 1 + Real.exp (-2 * T)) / (4 * T ^ 2)) *
      Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2

/-- End-to-end dark survival transfer bound against the dark Schur complement `τ_{Schur, [m]}(ω; ψ)`
(`general_graph_normal_form.tex`, Eq. `eq:end-to-end-dark-survival-transfer`). -/
def endToEndSurvivalTransferSchur
    (T dStar N ω normDeltaH normHdb normHdd normDeltaS : ℝ) : ℝ :=
  ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH +
    (normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2) *
      (1 + normHdd + normHdb + normDeltaS) *
      Real.exp (-(dStar / 4) * N * ω ^ 2)

/-! ## Section 3: Bright-Subspace Leakage & Two-Point `Z_u Z_v` Edge-Correlation Dressing -/

/-- First-order Duhamel bright-leakage kernel `((1 - exp(-T)) / (2 T))^2`
(`general_graph_normal_form.tex`, Eq. `eq:bright-leakage-duhamel-bound`). -/
def brightLeakageKernel (T : ℝ) : ℝ :=
  ((1 - Real.exp (-T)) / (2 * T)) ^ 2

/-- Unnormalized bright-subspace leakage bound
`brightLeakageKernel T * exp(-(d_* / 4) N ω^2) * ‖H_{db}‖^2` for
`‖P_{bright} |Ψ̃_{[m]}(ω)⟩‖^2`
(`general_graph_normal_form.tex`, Eq. `eq:bright-leakage-duhamel-bound`). -/
def brightLeakageBound (T dStar N ω normHdb : ℝ) : ℝ :=
  brightLeakageKernel T * Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2

/-- Two-point `Z_u Z_v` cut-edge frustration coefficient
`C_{L, [m]}(ω, T) = (1 - exp(-T)) / (4 T^2) + ((‖W_{bb}‖ + (d_* / 4) N ω^2) / (2 T)) * brightLeakageKernel T`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-zz-cut-dressing-bound`). -/
def cutDressingCoeff (T dStar N ω normWbb : ℝ) : ℝ :=
  (1 - Real.exp (-T)) / (4 * T ^ 2) +
    ((normWbb + (dStar / 4) * N * ω ^ 2) / (2 * T)) * brightLeakageKernel T

/-- Normalized two-point `Z_u Z_v` cut-edge frustration bound
`cutDressingCoeff T dStar N ω normWbb * exp(-(d_* / 4) N ω^2) * ‖H_{db}‖^2 / τ_m`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-zz-cut-dressing-bound`). -/
def normalizedCutDressingBound
    (T dStar N ω normWbb normHdb τ_m : ℝ) : ℝ :=
  cutDressingCoeff T dStar N ω normWbb *
    Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2 / τ_m

end QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation

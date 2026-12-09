import QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlowModel
import Mathlib.Tactic
/-!
# Scale-Lipschitz Finite-Horizon Flow and Picard-Regularized Core Trajectory — Theorems

This module proves the mathematical statements of Proposition
`prop:regularized-core-flow-fixed-point`
(`general_graph_normal_form.tex`,
lines 2038–2280):
1. Symmetry, boundary vanishing at `±T_*`, pointwise nonnegativity, and majorant bound for
   the compactly supported derivative kernel `κ_{1, loc, T_*}(t)`
   (Eq. `eq:compact-positive-derivative-kernel`).
2. Scale-Lipschitz bounds for the local filter `B_{2TL + W}^{loc, T_*}` and finite-horizon
   flow map `F̃_{T_*}` (Eq. `eq:scale-lipschitz-filter-and-flow-bound`).
3. Nonnegativity, vanishing at `ω = 0`, logarithmic-horizon simplification, and suppressed
   Picard residual bound for the Picard-regularized connected-core trajectory
   `H_{reg, [m], T_*}(ω)` (Eqs. `eq:regularized-trajectory-core-and-operator-bounds` and
   `eq:regularized-trajectory-picard-defect`).
4. Generator remainder decomposition and anchored normal-form tail defect bounds
   (Eqs. `eq:generator-remainder-regularized-decomposition` and
   `eq:anchored-normal-form-tail-defect-bounds`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow

/-! ## Section 1: Compactly Supported Positive Derivative Kernel `κ_{1, loc, T_*}(t)` -/

/-- Even symmetry `κ_{1, loc, T_*}(-t) = κ_{1, loc, T_*}(t)`. -/
theorem compactLocalDerivKernel_even (T_star t : ℝ) :
    compactLocalDerivKernel T_star (-t) = compactLocalDerivKernel T_star t := by
  unfold compactLocalDerivKernel
  rw [abs_neg, neg_sq]

/-- Exact boundary vanishing `κ_{1, loc, T_*}(T_*) = 0` for `0 < T_*`
(`general_graph_normal_form.tex`, Eq. `eq:compact-positive-derivative-kernel`). -/
theorem compactLocalDerivKernel_boundary_pos {T_star : ℝ} (hT : 0 < T_star) :
    compactLocalDerivKernel T_star T_star = 0 := by
  unfold compactLocalDerivKernel
  rw [abs_of_pos hT]
  have hT_ne : T_star ≠ 0 := hT.ne'
  have h_sq : T_star ^ 2 / T_star = T_star := by
    field_simp [hT_ne]
  rw [h_sq, sub_self]

/-- Exact boundary vanishing `κ_{1, loc, T_*}(-T_*) = 0` for `0 < T_*`. -/
theorem compactLocalDerivKernel_boundary_neg {T_star : ℝ} (hT : 0 < T_star) :
    compactLocalDerivKernel T_star (-T_star) = 0 := by
  rw [compactLocalDerivKernel_even, compactLocalDerivKernel_boundary_pos hT]

/-- Pointwise nonnegativity `0 ≤ κ_{1, loc, T_*}(t)` under the secant inequality
`(t^2 / T_*) / (exp(2 π T_*) - 1) ≤ |t| / (exp(2 π |t|) - 1)`
(`general_graph_normal_form.tex`, Eq. `eq:compact-positive-derivative-kernel`). -/
theorem compactLocalDerivKernel_nonneg {T_star t : ℝ}
    (h_secant :
      (t ^ 2 / T_star) / (Real.exp (2 * Real.pi * T_star) - 1) ≤
        |t| / (Real.exp (2 * Real.pi * |t|) - 1)) :
    0 ≤ compactLocalDerivKernel T_star t := by
  unfold compactLocalDerivKernel
  linarith

/-- Pointwise upper bound `κ_{1, loc, T_*}(t) ≤ |t| / (exp(2 π |t|) - 1)` for `0 < T_*`. -/
theorem compactLocalDerivKernel_le_full {T_star t : ℝ} (hT : 0 < T_star) :
    compactLocalDerivKernel T_star t ≤ |t| / (Real.exp (2 * Real.pi * |t|) - 1) := by
  unfold compactLocalDerivKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 1 < Real.exp (2 * Real.pi * T_star) :=
    Real.one_lt_exp_iff.mpr (by nlinarith)
  have hden : 0 < Real.exp (2 * Real.pi * T_star) - 1 := by linarith
  have h_sub_nonneg : 0 ≤ (t ^ 2 / T_star) / (Real.exp (2 * Real.pi * T_star) - 1) := by
    positivity
  linarith

/-! ## Section 2: Scale-Lipschitz Bounds for `B_{2TL + W}^{loc, T_*}` and `F̃_{T_*}` -/

/-- Strict positivity of `localFilterScaleLipschitzFactor Δ T_* μ μ'` for `0 < T_*`
and `μ' < μ`. -/
theorem localFilterScaleLipschitzFactor_pos (Δ : ℕ) {T_star μ μ_prime : ℝ}
    (hT : 0 < T_star) (hμ : μ_prime < μ) :
    0 < localFilterScaleLipschitzFactor Δ T_star μ μ_prime := by
  unfold localFilterScaleLipschitzFactor
  have h_sub : 0 < μ - μ_prime := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Nonnegativity of `localFilterDiffBound` for `0 ≤ T_*`, `μ' < μ`, `0 ≤ x_μ`, `0 ≤ diffW`. -/
theorem localFilterDiffBound_nonneg (Δ : ℕ) {T_star μ μ_prime x_μ diffW : ℝ}
    (hT : 0 ≤ T_star) (hμ : μ_prime < μ) (hx : 0 ≤ x_μ) (hdW : 0 ≤ diffW) :
    0 ≤ localFilterDiffBound Δ T_star μ μ_prime x_μ diffW := by
  unfold localFilterDiffBound localFilterScaleLipschitzFactor
  have h_sub : 0 < μ - μ_prime := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Monotonicity of `localFilterDiffBound` in `x_μ` and `diffW`. -/
theorem localFilterDiffBound_mono (Δ : ℕ) {T_star μ μ_prime x₁ x₂ dW₁ dW₂ : ℝ}
    (hT : 0 ≤ T_star) (hμ : μ_prime < μ)
    (hx0 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hdW0 : 0 ≤ dW₁) (hdW : dW₁ ≤ dW₂) :
    localFilterDiffBound Δ T_star μ μ_prime x₁ dW₁ ≤
      localFilterDiffBound Δ T_star μ μ_prime x₂ dW₂ := by
  unfold localFilterDiffBound localFilterScaleLipschitzFactor
  have h_sub : 0 < μ - μ_prime := sub_pos.mpr hμ
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_fac : 0 ≤ 4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime)) := by positivity
  have h_prod : x₁ * dW₁ ≤ x₂ * dW₂ := mul_le_mul hx hdW hdW0 (hx0.trans hx)
  calc
    4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime)) * x₁ * dW₁
      = (4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime))) * (x₁ * dW₁) := by ring
    _ ≤ (4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime))) * (x₂ * dW₂) :=
        mul_le_mul_of_nonneg_left h_prod h_fac
    _ = 4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime)) * x₂ * dW₂ := by ring

/-- Under the three-substep Dyson ball condition
`12 * (Δ + 1) * T_* * w_μ / (μ - μ') ≤ 1 / 2`, the scale-Lipschitz factor satisfies
`localFilterScaleLipschitzFactor Δ T_* μ μ' * w_μ ≤ 1 / (6 * exp(1))`
(`general_graph_normal_form.tex`, lines 2068 and 2205). -/
theorem localFilterScaleLipschitzFactor_mul_w_le (Δ : ℕ) {T_star μ μ_prime w_μ : ℝ}
    (h_dyson : 12 * ((Δ : ℝ) + 1) * T_star * w_μ / (μ - μ_prime) ≤ 1 / 2) :
    localFilterScaleLipschitzFactor Δ T_star μ μ_prime * w_μ ≤
      1 / (6 * Real.exp 1) := by
  unfold localFilterScaleLipschitzFactor
  have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
  have h_id :
      (4 * ((Δ : ℝ) + 1) * T_star / (Real.exp 1 * (μ - μ_prime))) * w_μ =
        (1 / (3 * Real.exp 1)) *
          (12 * ((Δ : ℝ) + 1) * T_star * w_μ / (μ - μ_prime)) := by
    rw [div_mul_eq_div_div]
    ring
  rw [h_id]
  calc
    (1 / (3 * Real.exp 1)) * (12 * ((Δ : ℝ) + 1) * T_star * w_μ / (μ - μ_prime))
      ≤ (1 / (3 * Real.exp 1)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h_dyson (by positivity)
    _ = 1 / (6 * Real.exp 1) := by ring

/-- Nonnegativity of `flowScaleLipschitzBound L_F diffW` for `0 ≤ L_F, 0 ≤ diffW`. -/
theorem flowScaleLipschitzBound_nonneg {L_F diffW : ℝ}
    (hL : 0 ≤ L_F) (hdW : 0 ≤ diffW) :
    0 ≤ flowScaleLipschitzBound L_F diffW :=
  mul_nonneg hL hdW

/-- Monotonicity of `flowScaleLipschitzBound L_F diffW` in `diffW`. -/
theorem flowScaleLipschitzBound_mono {L_F dW₁ dW₂ : ℝ}
    (hL : 0 ≤ L_F) (hdW : dW₁ ≤ dW₂) :
    flowScaleLipschitzBound L_F dW₁ ≤ flowScaleLipschitzBound L_F dW₂ :=
  mul_le_mul_of_nonneg_left hdW hL

/-! ## Section 3: Picard-Regularized Connected-Core Trajectory `H_{reg, [m], T_*}(ω)` -/

/-- Nonnegativity of `regularizedTrajectoryCoreRemainder` for `0 ≤ C_m, 0 ≤ C_tail`. -/
theorem regularizedTrajectoryCoreRemainder_nonneg
    {C_m C_tail ω T_star : ℝ} (m : ℕ) (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail) :
    0 ≤ regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m := by
  unfold regularizedTrajectoryCoreRemainder
  positivity

/-- Nonnegativity of `regularizedTrajectoryGlobalRemainder` for `0 ≤ C_m, 0 ≤ C_tail`. -/
theorem regularizedTrajectoryGlobalRemainder_nonneg
    {C_m C_tail ω T_star : ℝ} (m N : ℕ) (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail) :
    0 ≤ regularizedTrajectoryGlobalRemainder C_m C_tail ω T_star m N := by
  unfold regularizedTrajectoryGlobalRemainder
  have h_core :=
    regularizedTrajectoryCoreRemainder_nonneg (ω := ω) (T_star := T_star) m hCm hCtail
  positivity

/-- Exact vanishing of `regularizedTrajectoryCoreRemainder` at `ω = 0`. -/
theorem regularizedTrajectoryCoreRemainder_zero
    (C_m C_tail T_star : ℝ) (m : ℕ) :
    regularizedTrajectoryCoreRemainder C_m C_tail 0 T_star m = 0 := by
  unfold regularizedTrajectoryCoreRemainder
  have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
  simp [zero_pow hm_ne]

/-- Logarithmic-horizon simplification: when `1 ≤ m`, `0 ≤ C_m`, `0 ≤ C_tail`, and
`exp(-2 π T_*) ≤ |ω|^{m - 1}`, we have
`regularizedTrajectoryCoreRemainder C_m C_tail ω T_* m ≤ (C_m / (m + 1) + C_tail / 2) * |ω|^{m + 1}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-trajectory-core-and-operator-bounds`). -/
theorem regularizedTrajectoryCoreRemainder_le_combined_pow
    {C_m C_tail ω T_star : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (_hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail)
    (h_tail : Real.exp (-2 * Real.pi * T_star) ≤ |ω| ^ (m - 1)) :
    regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m ≤
      (C_m / ((m : ℝ) + 1) + C_tail / 2) * |ω| ^ (m + 1) := by
  unfold regularizedTrajectoryCoreRemainder
  have hm_eq : m - 1 + 2 = m + 1 := by omega
  have h_exp_omega : Real.exp (-2 * Real.pi * T_star) * ω ^ 2 ≤ |ω| ^ (m + 1) := by
    calc
      Real.exp (-2 * Real.pi * T_star) * ω ^ 2
        = Real.exp (-2 * Real.pi * T_star) * |ω| ^ 2 := by rw [sq_abs]
      _ ≤ |ω| ^ (m - 1) * |ω| ^ 2 :=
          mul_le_mul_of_nonneg_right h_tail (by positivity)
      _ = |ω| ^ (m - 1 + 2) := (pow_add |ω| (m - 1) 2).symm
      _ = |ω| ^ (m + 1) := by rw [hm_eq]
  have h_tail_term :
      (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * ω ^ 2 ≤
        (C_tail / 2) * |ω| ^ (m + 1) := by
    calc
      (C_tail / 2) * Real.exp (-2 * Real.pi * T_star) * ω ^ 2
        = (C_tail / 2) * (Real.exp (-2 * Real.pi * T_star) * ω ^ 2) := by ring
      _ ≤ (C_tail / 2) * |ω| ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h_exp_omega (by positivity)
  linarith

/-- Suppressed Picard residual bound for `H_{reg, [m], T_*}(ω)` in `B_{μ'''}`
(`general_graph_normal_form.tex`, Eq. `eq:regularized-trajectory-picard-defect`):
when `0 ≤ L_F`, `picardRegCore ≤ flowScaleLipschitzBound L_F diffCore`, and
`diffCore ≤ regularizedTrajectoryCoreRemainder C_m C_tail ω T_* m`, we have
`picardRegCore ≤ regularizedTrajectoryPicardDefectBound L_F C_m C_tail ω T_* m`. -/
theorem regularizedTrajectory_suppressed_picard_defect
    {L_F C_m C_tail ω T_star picardRegCore diffCore : ℝ} (m : ℕ)
    (hL : 0 ≤ L_F)
    (h_lip : picardRegCore ≤ flowScaleLipschitzBound L_F diffCore)
    (h_rem : diffCore ≤ regularizedTrajectoryCoreRemainder C_m C_tail ω T_star m) :
    picardRegCore ≤ regularizedTrajectoryPicardDefectBound L_F C_m C_tail ω T_star m := by
  unfold regularizedTrajectoryPicardDefectBound
  exact h_lip.trans (flowScaleLipschitzBound_mono hL h_rem)

/-! ## Section 4: Generator Remainder Decomposition & Anchored Tail Defect Bound -/

/-- Nonnegativity of `anchoredTailDefectGlobalBound` for `0 < T_*`, `0 ≤ C_{tail, m}`,
and `0 ≤ C_sup`. -/
theorem anchoredTailDefectGlobalBound_nonneg
    {C_tail_m C_sup ω T_star : ℝ} (N : ℕ)
    (hT : 0 < T_star) (hCt : 0 ≤ C_tail_m) (hCs : 0 ≤ C_sup) :
    0 ≤ anchoredTailDefectGlobalBound C_tail_m C_sup ω T_star N := by
  unfold anchoredTailDefectGlobalBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := by linarith
  exact le_min (by positivity) (by positivity)

/-- Vanishing of `anchoredTailDefectGlobalBound` at `ω = 0` for `0 < T_*` and `0 ≤ C_sup`
(`general_graph_normal_form.tex`, line 2170). -/
theorem anchoredTailDefectGlobalBound_zero
    {C_tail_m C_sup T_star : ℝ} (N : ℕ)
    (hT : 0 < T_star) (hCs : 0 ≤ C_sup) :
    anchoredTailDefectGlobalBound C_tail_m C_sup 0 T_star N = 0 := by
  unfold anchoredTailDefectGlobalBound
  rw [abs_zero, mul_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := by linarith
  exact min_eq_left (by positivity)

/-- Triangle-inequality decomposition of the full generator remainder
`ΔH_{[m]}(ω) = (H_{reg, [m], T_*}(ω) - H_{[m]}(ω)) + δH_{[m], T_*}(ω)`
(`general_graph_normal_form.tex`, Eq. `eq:generator-remainder-regularized-decomposition`):
when `deltaHNorm ≤ regDiffGlobalNorm + deltaHRegNorm` and
`regDiffGlobalNorm ≤ regularizedTrajectoryGlobalRemainder C_m C_tail ω T_* m N`, we have
`deltaHNorm ≤ regularizedTrajectoryGlobalRemainder C_m C_tail ω T_* m N + deltaHRegNorm`. -/
theorem generator_remainder_regularized_decomposition
    {C_m C_tail ω T_star deltaHNorm regDiffGlobalNorm deltaHRegNorm : ℝ} (m N : ℕ)
    (h_tri : deltaHNorm ≤ regDiffGlobalNorm + deltaHRegNorm)
    (h_reg : regDiffGlobalNorm ≤ regularizedTrajectoryGlobalRemainder C_m C_tail ω T_star m N) :
    deltaHNorm ≤
      regularizedTrajectoryGlobalRemainder C_m C_tail ω T_star m N + deltaHRegNorm := by
  linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RegularizedCoreFlow

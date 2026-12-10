import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlowModel
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Positive-Kernel Commutator Resolution and Generator-Error Flow — Theorems

This module proves the mathematical statements of Proposition
`prop:first-order-commutator-error-flow`
(`general_graph_normal_form.tex`,
lines 1679–1882):
1. Positivity, monotonicity, and rational-exponential majorant bounds for the tail integral
   `2 ∫_{T_*}^∞ κ_1(t) dt` of the positive first-derivative Bernoulli kernel `κ_1(t)`
   (Eq. `eq:kappa1-tail-exact-and-exponential-bound`).
2. Nonnegativity, monotonicity, and Riccati differential reduction of the unconditional
   global operator-norm error-flow inequality
   (Eq. `eq:unconditional-global-error-flow-inequality`).
3. Connected-core Dyson contraction and extensive `O(N)` global operator-norm bounds for
   the inner trajectory `Y_{[m]}(ω, s)` on `|s| ≤ T_*`
   (Eq. `eq:inner-trajectory-core-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow

/-! ## Section 1: Positive Kernel `κ_1(t)` Tail Integral Bounds -/

/-- Strict positivity of `kappa1TailSimpleBound T_* = (2 / π^2) exp(-π T_*)` for all `T_* : ℝ`. -/
theorem kappa1TailSimpleBound_pos (T_star : ℝ) :
    0 < kappa1TailSimpleBound T_star := by
  unfold kappa1TailSimpleBound
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Strict positivity of `kappa1TailRationalBound T_*` for `0 < T_*`. -/
theorem kappa1TailRationalBound_pos {T_star : ℝ} (hT : 0 < T_star) :
    0 < kappa1TailRationalBound T_star := by
  unfold kappa1TailRationalBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_pos : 0 < Real.exp (-2 * Real.pi * T_star) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := by linarith
  positivity

/-- Exact-to-rational tail inequality (`general_graph_normal_form.tex`,
Eq. `eq:kappa1-tail-exact-and-exponential-bound`):
when `0 ≤ T_*`, `kappaTStar ≤ e^{-2 π T_*} / (2 π (1 - e^{-2 π T_*}))`, and
`li2Val ≤ e^{-2 π T_*} / (1 - e^{-2 π T_*})`, we have
`kappa1TailExact T_* kappaTStar li2Val ≤ kappa1TailRationalBound T_*`. -/
theorem kappa1TailExact_le_rational {T_star kappaTStar li2Val : ℝ}
    (hT : 0 ≤ T_star)
    (hkappa :
      kappaTStar ≤
        Real.exp (-2 * Real.pi * T_star) /
          (2 * Real.pi * (1 - Real.exp (-2 * Real.pi * T_star))))
    (hli2 :
      li2Val ≤
        Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star))) :
    kappa1TailExact T_star kappaTStar li2Val ≤ kappa1TailRationalBound T_star := by
  unfold kappa1TailExact kappa1TailRationalBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  set E : ℝ := Real.exp (-2 * Real.pi * T_star) / (1 - Real.exp (-2 * Real.pi * T_star))
  have h_kappa_rewrite :
      Real.exp (-2 * Real.pi * T_star) /
          (2 * Real.pi * (1 - Real.exp (-2 * Real.pi * T_star))) =
        E / (2 * Real.pi) := by
    dsimp only [E]
    rw [div_div, mul_comm (1 - Real.exp (-2 * Real.pi * T_star)) (2 * Real.pi)]
  have h_term1 : 2 * T_star * kappaTStar ≤ (T_star / Real.pi) * E := by
    have hk : kappaTStar ≤ E / (2 * Real.pi) := hkappa.trans_eq h_kappa_rewrite
    calc
      2 * T_star * kappaTStar
        ≤ 2 * T_star * (E / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (T_star / Real.pi) * E := by
          field_simp [hpi_ne]
  have h_term2 : li2Val / (2 * Real.pi ^ 2) ≤ (1 / (2 * Real.pi ^ 2)) * E := by
    calc
      li2Val / (2 * Real.pi ^ 2)
        ≤ E / (2 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right hli2 (by positivity)
      _ = (1 / (2 * Real.pi ^ 2)) * E := by ring
  linarith

/-- Monotone decay of `kappa1TailSimpleBound T_*` with respect to the cutoff `T_*`:
for `T_1 ≤ T_2`, `kappa1TailSimpleBound T_2 ≤ kappa1TailSimpleBound T_1`. -/
theorem kappa1TailSimpleBound_anti {T_1 T_2 : ℝ} (hT : T_1 ≤ T_2) :
    kappa1TailSimpleBound T_2 ≤ kappa1TailSimpleBound T_1 := by
  unfold kappa1TailSimpleBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : Real.exp (-Real.pi * T_2) ≤ Real.exp (-Real.pi * T_1) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-! ## Section 2: Unconditional Global Operator-Norm Error-Flow Differential Inequality -/

/-- Nonnegativity of `errorFlowCommutatorBound` when all norm inputs are nonnegative. -/
theorem errorFlowCommutatorBound_nonneg
    {commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ}
    (hcM : 0 ≤ commCMinus) (hdHm : 0 ≤ doubleCommHm)
    (hdDH : 0 ≤ doubleCommDeltaH) (hsup : 0 ≤ supTrajComm)
    (hDH : 0 ≤ deltaHNorm) (hy0 : 0 ≤ y0Norm) :
    0 ≤ errorFlowCommutatorBound
          commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm := by
  unfold errorFlowCommutatorBound
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Nonnegativity of `errorFlowTotalBound` when all norm inputs are nonnegative. -/
theorem errorFlowTotalBound_nonneg
    {picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm : ℝ}
    (hpic : 0 ≤ picardNorm) (hcM : 0 ≤ commCMinus) (hdHm : 0 ≤ doubleCommHm)
    (hdDH : 0 ≤ doubleCommDeltaH) (hsup : 0 ≤ supTrajComm)
    (hDH : 0 ≤ deltaHNorm) (hy0 : 0 ≤ y0Norm) :
    0 ≤ errorFlowTotalBound
          picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm := by
  unfold errorFlowTotalBound
  have h_comm := errorFlowCommutatorBound_nonneg (T_star := T_star) hcM hdHm hdDH hsup hDH hy0
  linarith

/-- Componentwise monotonicity of `errorFlowTotalBound` in the Picard and commutator terms. -/
theorem errorFlowTotalBound_mono
    {picard₁ picard₂ cM₁ cM₂ dHm₁ dHm₂ dDH₁ dDH₂ sup₁ sup₂ T_star deltaHNorm y0Norm : ℝ}
    (hpic : picard₁ ≤ picard₂) (hcM : cM₁ ≤ cM₂)
    (hdHm : dHm₁ ≤ dHm₂) (hdDH : dDH₁ ≤ dDH₂) (hsup : sup₁ ≤ sup₂) :
    errorFlowTotalBound picard₁ cM₁ dHm₁ dDH₁ sup₁ T_star deltaHNorm y0Norm ≤
      errorFlowTotalBound picard₂ cM₂ dHm₂ dDH₂ sup₂ T_star deltaHNorm y0Norm := by
  unfold errorFlowTotalBound errorFlowCommutatorBound
  linarith

/-- Reduction of `errorFlowTotalBound` to the scalar Riccati differential bound
`picardNorm + errorFlowRiccatiRate L_minus L_hm L_traj T_star y0Norm * deltaHNorm + (1 / 12) * L_quad * deltaHNorm ^ 2`
under linear/quadratic commutator bounds (`general_graph_normal_form.tex`,
Eq. `eq:unconditional-global-error-flow-inequality`). -/
theorem errorFlowTotalBound_le_riccati
    {picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm
     L_minus L_hm L_traj L_quad T_star deltaHNorm y0Norm : ℝ}
    (hcM : commCMinus ≤ L_minus * deltaHNorm)
    (hdHm : doubleCommHm ≤ L_hm * deltaHNorm)
    (hdDH : doubleCommDeltaH ≤ L_quad * deltaHNorm ^ 2)
    (hsup : supTrajComm ≤ L_traj * deltaHNorm) :
    errorFlowTotalBound
        picardNorm commCMinus doubleCommHm doubleCommDeltaH supTrajComm T_star deltaHNorm y0Norm ≤
      picardNorm +
        errorFlowRiccatiRate L_minus L_hm L_traj T_star y0Norm * deltaHNorm +
        (1 / 12) * L_quad * deltaHNorm ^ 2 := by
  unfold errorFlowTotalBound errorFlowCommutatorBound errorFlowRiccatiRate
  linarith

/-! ## Section 3: Connected-Core Locality of the Inner Trajectory `Y_{[m]}(ω, s)` -/

/-- Nonnegativity of `innerTrajectoryCoreBound ρ y0CoreNorm = y0CoreNorm / (1 - ρ)` for
`ρ < 1` and `0 ≤ y0CoreNorm`. -/
theorem innerTrajectoryCoreBound_nonneg {ρ y0CoreNorm : ℝ}
    (hρ1 : ρ < 1) (hy0 : 0 ≤ y0CoreNorm) :
    0 ≤ innerTrajectoryCoreBound ρ y0CoreNorm := by
  unfold innerTrajectoryCoreBound
  have h_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
  positivity

/-- Half-radius Dyson contraction bound `innerTrajectoryCoreBound ρ y0CoreNorm ≤ 2 * y0CoreNorm`
for `ρ ≤ 1 / 2` and `0 ≤ y0CoreNorm` (`general_graph_normal_form.tex`,
Eq. `eq:inner-trajectory-core-bound`). -/
theorem innerTrajectoryCoreBound_le_two_mul {ρ y0CoreNorm : ℝ}
    (hρ_half : ρ ≤ 1 / 2) (hy0 : 0 ≤ y0CoreNorm) :
    innerTrajectoryCoreBound ρ y0CoreNorm ≤ 2 * y0CoreNorm := by
  unfold innerTrajectoryCoreBound
  have h_inv : 1 / (1 - ρ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - ρ)]
    linarith
  calc
    y0CoreNorm / (1 - ρ)
      = y0CoreNorm * (1 / (1 - ρ)) := by rw [div_eq_mul_one_div]
    _ ≤ y0CoreNorm * 2 := mul_le_mul_of_nonneg_left h_inv hy0
    _ = 2 * y0CoreNorm := by ring

/-- Extensive global operator-norm bound for the inner trajectory `Y_{[m]}(ω, s)` on `|s| ≤ T_*`
(`general_graph_normal_form.tex`, Eq. `eq:inner-trajectory-core-bound`):
when `ρ ≤ 1 / 2`, `0 ≤ y0CoreNorm`, `trajGlobalNorm ≤ exp(-μ'') * trajCoreNorm * N`, and
`trajCoreNorm ≤ innerTrajectoryCoreBound ρ y0CoreNorm`, we have
`trajGlobalNorm ≤ innerTrajectoryGlobalBound μ'' y0CoreNorm N`. -/
theorem innerTrajectory_global_norm_bound
    {ρ μ_double_prime y0CoreNorm trajGlobalNorm trajCoreNorm : ℝ} (N : ℕ)
    (hρ_half : ρ ≤ 1 / 2) (hy0 : 0 ≤ y0CoreNorm)
    (h_glob : trajGlobalNorm ≤ Real.exp (-μ_double_prime) * trajCoreNorm * (N : ℝ))
    (h_core : trajCoreNorm ≤ innerTrajectoryCoreBound ρ y0CoreNorm) :
    trajGlobalNorm ≤ innerTrajectoryGlobalBound μ_double_prime y0CoreNorm N := by
  unfold innerTrajectoryGlobalBound
  have h_two := h_core.trans (innerTrajectoryCoreBound_le_two_mul hρ_half hy0)
  have h_scale :
      Real.exp (-μ_double_prime) * trajCoreNorm ≤
        2 * Real.exp (-μ_double_prime) * y0CoreNorm := by
    calc
      Real.exp (-μ_double_prime) * trajCoreNorm
        ≤ Real.exp (-μ_double_prime) * (2 * y0CoreNorm) :=
          mul_le_mul_of_nonneg_left h_two (Real.exp_pos _).le
      _ = 2 * Real.exp (-μ_double_prime) * y0CoreNorm := by ring
  exact h_glob.trans (mul_le_mul_of_nonneg_right h_scale (Nat.cast_nonneg N))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratorErrorFlow

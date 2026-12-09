import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparatorModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Overlapping-Local Interaction Profile and Paid Suzuki Comparator

This module proves the overlapping-local transport majorant bounds, right-relative generator disk
quadratic bound, bipartite graph nested-commutator defect bounds, and growing-order paid Suzuki
comparator step error, rational stage Lipschitz/perturbation, and finite graph-state error budgets
from
`locality_profile.tex`
and
`suzuki_comparison.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator

/-! ## Section 1: Overlapping-Local Termwise Defect Mass & Transport Majorant -/

/-- Nonnegativity of `localTransportMajorant q g tau j` on `2 q g τ < 1`, and explicit transport
factor bounds `8`, `96 q g`, and `1536 q² g²` at the disk boundary `2 q g τ = 3 / 8` for `j = 0, 1, 2`
(`locality_profile.tex`, Lemma `lem:local-transport` and Lemma `lem:local-generator-disk`,
lines 50–57 and 156–159). -/
theorem localTransportMajorant_nonneg_and_three_eighths_bounds
    (q : ℕ) {g tau : ℝ} (j : ℕ)
    (hg : 0 ≤ g) (h_lt : 2 * (q : ℝ) * g * tau < 1)
    (h_tau : 2 * (q : ℝ) * g * tau = 3 / 8) :
    0 ≤ localTransportMajorant q g tau j ∧
      localTransportMajorant q g tau 0 = 512 / 125 ∧
      localTransportMajorant q g tau 0 ≤ 8 ∧
      localTransportMajorant q g tau 1 ≤ 96 * (q : ℝ) * g ∧
      localTransportMajorant q g tau 2 ≤ 1536 * (q : ℝ) ^ 2 * g ^ 2 := by
  have h_one_sub : 0 < 1 - 2 * (q : ℝ) * g * tau := by linarith
  have h_nonneg : 0 ≤ localTransportMajorant q g tau j := by
    unfold localTransportMajorant
    positivity
  have h_f2 : (Nat.factorial (0 + 2) : ℝ) = 2 := by
    exact_mod_cast (by decide : Nat.factorial 2 = 2)
  have h_f3 : (Nat.factorial (1 + 2) : ℝ) = 6 := by
    exact_mod_cast (by decide : Nat.factorial 3 = 6)
  have h_f4 : (Nat.factorial (2 + 2) : ℝ) = 24 := by
    exact_mod_cast (by decide : Nat.factorial 4 = 24)
  have hj0_eq : localTransportMajorant q g tau 0 = 512 / 125 := by
    unfold localTransportMajorant
    rw [h_tau, h_f2]
    norm_num
  have hj1_le : localTransportMajorant q g tau 1 ≤ 96 * (q : ℝ) * g := by
    unfold localTransportMajorant
    rw [h_tau, h_f3]
    have h1_eq :
        (2 * (q : ℝ) * g) ^ 1 * 6 / (2 * (1 - 3 / 8) ^ (1 + 3)) =
          (24576 / 625) * ((q : ℝ) * g) := by
      ring
    rw [h1_eq]
    have hq_g_nonneg : 0 ≤ (q : ℝ) * g := by positivity
    linarith
  have hj2_le : localTransportMajorant q g tau 2 ≤ 1536 * (q : ℝ) ^ 2 * g ^ 2 := by
    unfold localTransportMajorant
    rw [h_tau, h_f4]
    have h2_eq :
        (2 * (q : ℝ) * g) ^ 2 * 24 / (2 * (1 - 3 / 8) ^ (2 + 3)) =
          (1572864 / 3125) * ((q : ℝ) ^ 2 * g ^ 2) := by
      ring
    rw [h2_eq]
    have hq2_g2_nonneg : 0 ≤ (q : ℝ) ^ 2 * g ^ 2 := by positivity
    linarith
  refine ⟨h_nonneg, hj0_eq, by linarith, hj1_le, hj2_le⟩

/-- Right-relative generator disk bound (`locality_profile.tex`, Lemma `lem:local-generator-disk`,
lines 155–163):
on `|z| ≤ (64 q g)⁻¹` (i.e., `64 q g |z| ≤ 1`) with `0 ≤ d_budget`, `0 ≤ g`, and `0 ≤ z_abs`:
1. The 12-step transport time `τ = 12 |z|` satisfies `2 q g (12 |z|) ≤ 3 / 8 < 1 / 2`.
2. `localGeneratorDiskQuadratic d_budget q g z_abs ≤ (561 / 512) d_budget ≤ 2 d_budget`. -/
theorem localGeneratorDiskQuadratic_le
    {d_budget g z_abs : ℝ} (q : ℕ)
    (hd : 0 ≤ d_budget) (hg : 0 ≤ g) (hz : 0 ≤ z_abs)
    (h_disk : 64 * (q : ℝ) * g * z_abs ≤ 1) :
    2 * (q : ℝ) * g * (12 * z_abs) ≤ 3 / 8 ∧
      (3 : ℝ) / 8 < 1 / 2 ∧
      localGeneratorDiskQuadratic d_budget q g z_abs ≤ (561 / 512) * d_budget ∧
      (561 / 512) * d_budget ≤ 2 * d_budget ∧
      localGeneratorDiskQuadratic d_budget q g z_abs ≤ 2 * d_budget := by
  unfold localGeneratorDiskQuadratic
  have hx0 : 0 ≤ 64 * (q : ℝ) * g * z_abs := by positivity
  have hx_sq : (64 * (q : ℝ) * g * z_abs) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h_disk)]
  have h_q2 : 64 * (q : ℝ) ^ 2 * g ^ 2 * z_abs ^ 2 ≤ 1 / 64 := by
    have h_eq :
        64 * (q : ℝ) ^ 2 * g ^ 2 * z_abs ^ 2 = (1 / 64) * (64 * (q : ℝ) * g * z_abs) ^ 2 := by
      ring
    linarith
  have h_inner :
      8 + 48 * (q : ℝ) * g * z_abs + 64 * (q : ℝ) ^ 2 * g ^ 2 * z_abs ^ 2 ≤ 561 / 64 := by
    linarith
  have h_prod :
      (d_budget / 8) * (8 + 48 * (q : ℝ) * g * z_abs + 64 * (q : ℝ) ^ 2 * g ^ 2 * z_abs ^ 2) ≤
        (561 / 512) * d_budget := by
    have h_mul := mul_le_mul_of_nonneg_left h_inner (by positivity : 0 ≤ d_budget / 8)
    linarith
  refine ⟨by linarith, by norm_num, h_prod, by linarith, by linarith⟩

/-- Nonnegativity and zero-coupling vanishing of `localDefectMassUpperBound`, `bipartiteDefectH`,
and `bipartiteDefectL` (`locality_profile.tex`, lines 46 and 280–295). -/
theorem bipartite_defects_nonneg_and_zero
    (N q E degSqSum : ℕ) {g omega : ℝ}
    (hg : 0 ≤ g) (h_omega : 0 ≤ omega) :
    (0 ≤ localDefectMassUpperBound N q g ∧ localDefectMassUpperBound N q 0 = 0) ∧
      (0 ≤ bipartiteDefectH E omega ∧ bipartiteDefectH E 0 = 0) ∧
      (0 ≤ bipartiteDefectL degSqSum omega ∧ bipartiteDefectL degSqSum 0 = 0) := by
  unfold localDefectMassUpperBound bipartiteDefectH bipartiteDefectL
  refine ⟨⟨by positivity, by ring⟩, ⟨by positivity, by ring⟩, ⟨by positivity, by ring⟩⟩

/-! ## Section 2: Growing-Order Paid Suzuki Native Comparator (`suzuki_comparison.tex`) -/

/-- Stage count lower bound `3 ≤ L_s` and sufficient rational depth condition for
`suzukiExplicitStepError s N q g T r ≤ delta` (`suzuki_comparison.tex`,
Proposition `prop:suzuki-native-comparator`, Eqs. `eq:suzuki-rational-depth` and
`eq:suzuki-explicit-error`, lines 23 and 35–71). -/
theorem suzukiElementaryCount_ge_three_and_step_error_le_delta
    (s : ℕ) {N q : ℕ} {g T r delta : ℝ}
    (hr : 0 < r)
    (h_depth :
      (3 * (suzukiElementaryCount s : ℝ) * (N : ℝ) * g * T / (2 * (s : ℝ) + 1)) *
        (4 * (q : ℝ) * g * (suzukiElementaryCount s : ℝ) * T) ^ (2 * s) ≤
        delta * r ^ (2 * s)) :
    3 ≤ suzukiElementaryCount s ∧
      suzukiExplicitStepError s N q g T r ≤ delta := by
  have h_pow_pos : 1 ≤ 5 ^ (s - 1) := Nat.one_le_pow (s - 1) 5 (by decide)
  have h_count : 3 ≤ suzukiElementaryCount s := by
    unfold suzukiElementaryCount
    omega
  unfold suzukiExplicitStepError
  have hr_pow_pos : 0 < r ^ (2 * s) := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hr_pow_pos]
  exact ⟨h_count, h_depth⟩

/-- Rational stage map `(1 / 4)`-Lipschitz bound on `[1, 2]`, center-stage error propagation,
and uniform stage perturbation bound `T L_s Ω δ_c ≤ η / 128` (`suzuki_comparison.tex`,
Lemma `lem:suzuki-rational-stages`, lines 105–121 and 170–173). -/
theorem suzuki_stage_map_lipschitz_and_perturbation_bound
    {x y p_approx p_exact delta_c s_real eta T L_s Omega : ℝ}
    (hx2 : x ≤ 2) (hy2 : y ≤ 2)
    (hp_err : |p_approx - p_exact| ≤ delta_c / (4 * s_real))
    (heta : 0 ≤ eta) (hT : 0 ≤ T) (hL : 0 < L_s) (hOmega : 0 < Omega) :
    |suzukiStageMap x - suzukiStageMap y| ≤ (1 / 4) * |x - y| ∧
      |suzukiCenterStage p_approx - suzukiCenterStage p_exact| ≤ delta_c / s_real ∧
      suzukiStagePerturbation T L_s Omega (suzukiStageTolerance eta T L_s Omega) ≤ eta / 128 := by
  unfold suzukiStageMap suzukiCenterStage suzukiStagePerturbation suzukiStageTolerance
  have h4x_ge : 2 ≤ 4 - x := by linarith
  have h4y_ge : 2 ≤ 4 - y := by linarith
  have h4x_ne : 4 - x ≠ 0 := by linarith
  have h4y_ne : 4 - y ≠ 0 := by linarith
  have h_prod_ge : 4 ≤ (4 - x) * (4 - y) := by nlinarith
  have h_diff_mul :
      ((4 - x)⁻¹ - (4 - y)⁻¹) * ((4 - x) * (4 - y)) = x - y := by
    calc
      ((4 - x)⁻¹ - (4 - y)⁻¹) * ((4 - x) * (4 - y))
        = ((4 - x)⁻¹ * (4 - x)) * (4 - y) - (4 - x) * ((4 - y)⁻¹ * (4 - y)) := by ring
      _ = 1 * (4 - y) - (4 - x) * 1 := by
        rw [inv_mul_cancel₀ h4x_ne, inv_mul_cancel₀ h4y_ne]
      _ = x - y := by ring
  have h_lip : |(4 - x)⁻¹ - (4 - y)⁻¹| ≤ (1 / 4) * |x - y| := by
    have h_abs_eq :
        |(4 - x)⁻¹ - (4 - y)⁻¹| * ((4 - x) * (4 - y)) = |x - y| := by
      calc
        |(4 - x)⁻¹ - (4 - y)⁻¹| * ((4 - x) * (4 - y))
          = |(4 - x)⁻¹ - (4 - y)⁻¹| * |(4 - x) * (4 - y)| := by
          rw [abs_of_pos (by linarith : 0 < (4 - x) * (4 - y))]
        _ = |((4 - x)⁻¹ - (4 - y)⁻¹) * ((4 - x) * (4 - y))| := (abs_mul _ _).symm
        _ = |x - y| := by rw [h_diff_mul]
    have h_four_le :
        4 * |(4 - x)⁻¹ - (4 - y)⁻¹| ≤ |(4 - x)⁻¹ - (4 - y)⁻¹| * ((4 - x) * (4 - y)) := by
      have h_mul := mul_le_mul_of_nonneg_left h_prod_ge (abs_nonneg ((4 - x)⁻¹ - (4 - y)⁻¹))
      linarith
    linarith
  have h_center : |(1 - 4 * p_approx) - (1 - 4 * p_exact)| ≤ delta_c / s_real := by
    have h_sub : (1 - 4 * p_approx) - (1 - 4 * p_exact) = (-4 : ℝ) * (p_approx - p_exact) := by
      ring
    rw [h_sub, abs_mul]
    have h_abs4 : |(-4 : ℝ)| = 4 := by norm_num
    rw [h_abs4]
    have h_mul4 := mul_le_mul_of_nonneg_left hp_err (by norm_num : (0 : ℝ) ≤ 4)
    have h_four_div : 4 * (delta_c / (4 * s_real)) = delta_c / s_real := by ring
    linarith
  have h_denom_pos : 0 < 128 * (1 + T) * L_s * Omega := by positivity
  have h_pert :
      T * L_s * Omega * (eta / (128 * (1 + T) * L_s * Omega)) ≤ eta / 128 := by
    rw [← mul_div_assoc, div_le_iff₀ h_denom_pos]
    have h_T_le : T ≤ 1 + T := by linarith
    have h_prod_nonneg : 0 ≤ (eta / 128) * (128 * L_s * Omega) := by positivity
    have h_step := mul_le_mul_of_nonneg_left h_T_le h_prod_nonneg
    linarith
  exact ⟨h_lip, h_center, h_pert⟩

/-- Four-part block error budget `η + η + η / 2 + η = (7 / 2) η < 4 η` and normalized output
trace-norm error bound `4 (4 η) / τ_0 = ε / 4096 ≤ ε` for `η = ε τ_0 / 2¹⁶` in
Theorem `thm:suzuki-finite-graph-state` (`suzuki_comparison.tex`, lines 235–252). -/
theorem suzuki_finite_graph_state_error_budget
    {eta eps tau_0 grid_err row_err sim_round_err synth_err : ℝ}
    (heta : 0 < eta) (htau : 0 < tau_0) (heps : 0 ≤ eps)
    (h_eta_def : eta = eps * tau_0 / 65536)
    (h_grid : grid_err ≤ eta)
    (h_row : row_err ≤ eta)
    (h_sim_round : sim_round_err ≤ eta / 2)
    (h_synth : synth_err ≤ eta) :
    suzukiFourPartBlockError grid_err row_err sim_round_err synth_err ≤ (7 / 2) * eta ∧
      (7 / 2) * eta < 4 * eta ∧
      suzukiFourPartBlockError grid_err row_err sim_round_err synth_err < 4 * eta ∧
      4 * (4 * eta) / tau_0 = eps / 4096 ∧
      eps / 4096 ≤ eps := by
  unfold suzukiFourPartBlockError
  have htau_ne : tau_0 ≠ 0 := ne_of_gt htau
  have h_norm_eq : 4 * (4 * eta) / tau_0 = eps / 4096 := by
    rw [h_eta_def]
    calc
      4 * (4 * (eps * tau_0 / 65536)) / tau_0
        = (eps / 4096) * (tau_0 / tau_0) := by ring
      _ = (eps / 4096) * 1 := by rw [div_self htau_ne]
      _ = eps / 4096 := mul_one _
  refine ⟨by linarith, by linarith, by linarith, h_norm_eq, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator

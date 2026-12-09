import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator
/-!
# Overlapping-Local Interaction Profile and Paid Suzuki Comparator Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSLocalityProfileComparatorRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalityProfileComparator

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `localTransportMajorant_nonneg_and_three_eighths_bounds`. -/
def LocalTransportMajorantNonnegAndThreeEighthsBoundsProp : Prop :=
  ∀ (q : ℕ) {g tau : ℝ} (j : ℕ),
    0 ≤ g → 2 * (q : ℝ) * g * tau < 1 →
    2 * (q : ℝ) * g * tau = 3 / 8 →
    0 ≤ localTransportMajorant q g tau j ∧
      localTransportMajorant q g tau 0 = 512 / 125 ∧
      localTransportMajorant q g tau 0 ≤ 8 ∧
      localTransportMajorant q g tau 1 ≤ 96 * (q : ℝ) * g ∧
      localTransportMajorant q g tau 2 ≤ 1536 * (q : ℝ) ^ 2 * g ^ 2

theorem check_localTransportMajorant_nonneg_and_three_eighths_bounds :
    LocalTransportMajorantNonnegAndThreeEighthsBoundsProp :=
  fun q {_ _} j hg h_lt h_tau =>
    localTransportMajorant_nonneg_and_three_eighths_bounds q j hg h_lt h_tau

/-- Independent restatement of `localGeneratorDiskQuadratic_le`. -/
def LocalGeneratorDiskQuadraticLeProp : Prop :=
  ∀ {d_budget g z_abs : ℝ} (q : ℕ),
    0 ≤ d_budget → 0 ≤ g → 0 ≤ z_abs →
    64 * (q : ℝ) * g * z_abs ≤ 1 →
    2 * (q : ℝ) * g * (12 * z_abs) ≤ 3 / 8 ∧
      (3 : ℝ) / 8 < 1 / 2 ∧
      localGeneratorDiskQuadratic d_budget q g z_abs ≤ (561 / 512) * d_budget ∧
      (561 / 512) * d_budget ≤ 2 * d_budget ∧
      localGeneratorDiskQuadratic d_budget q g z_abs ≤ 2 * d_budget

theorem check_localGeneratorDiskQuadratic_le :
    LocalGeneratorDiskQuadraticLeProp :=
  fun {_ _ _} q hd hg hz h_disk =>
    localGeneratorDiskQuadratic_le q hd hg hz h_disk

/-- Independent restatement of `bipartite_defects_nonneg_and_zero`. -/
def BipartiteDefectsNonnegAndZeroProp : Prop :=
  ∀ (N q E degSqSum : ℕ) {g omega : ℝ},
    0 ≤ g → 0 ≤ omega →
    (0 ≤ localDefectMassUpperBound N q g ∧ localDefectMassUpperBound N q 0 = 0) ∧
      (0 ≤ bipartiteDefectH E omega ∧ bipartiteDefectH E 0 = 0) ∧
      (0 ≤ bipartiteDefectL degSqSum omega ∧ bipartiteDefectL degSqSum 0 = 0)

theorem check_bipartite_defects_nonneg_and_zero :
    BipartiteDefectsNonnegAndZeroProp :=
  fun N q E degSqSum {_ _} hg h_omega =>
    bipartite_defects_nonneg_and_zero N q E degSqSum hg h_omega

/-- Independent restatement of `suzukiElementaryCount_ge_three_and_step_error_le_delta`. -/
def SuzukiElementaryCountGeThreeAndStepErrorLeDeltaProp : Prop :=
  ∀ (s : ℕ) {N q : ℕ} {g T r delta : ℝ},
    0 < r →
    (3 * (suzukiElementaryCount s : ℝ) * (N : ℝ) * g * T / (2 * (s : ℝ) + 1)) *
      (4 * (q : ℝ) * g * (suzukiElementaryCount s : ℝ) * T) ^ (2 * s) ≤
      delta * r ^ (2 * s) →
    3 ≤ suzukiElementaryCount s ∧
      suzukiExplicitStepError s N q g T r ≤ delta

theorem check_suzukiElementaryCount_ge_three_and_step_error_le_delta :
    SuzukiElementaryCountGeThreeAndStepErrorLeDeltaProp :=
  fun s {_ _} {_ _ _ _} hr h_depth =>
    suzukiElementaryCount_ge_three_and_step_error_le_delta s hr h_depth

/-- Independent restatement of `suzuki_stage_map_lipschitz_and_perturbation_bound`. -/
def SuzukiStageMapLipschitzAndPerturbationBoundProp : Prop :=
  ∀ {x y p_approx p_exact delta_c s_real eta T L_s Omega : ℝ},
    x ≤ 2 → y ≤ 2 →
    |p_approx - p_exact| ≤ delta_c / (4 * s_real) →
    0 ≤ eta → 0 ≤ T → 0 < L_s → 0 < Omega →
    |suzukiStageMap x - suzukiStageMap y| ≤ (1 / 4) * |x - y| ∧
      |suzukiCenterStage p_approx - suzukiCenterStage p_exact| ≤ delta_c / s_real ∧
      suzukiStagePerturbation T L_s Omega (suzukiStageTolerance eta T L_s Omega) ≤ eta / 128

theorem check_suzuki_stage_map_lipschitz_and_perturbation_bound :
    SuzukiStageMapLipschitzAndPerturbationBoundProp :=
  fun hx2 hy2 hp_err heta hT hL hOmega =>
    suzuki_stage_map_lipschitz_and_perturbation_bound hx2 hy2 hp_err heta hT hL hOmega

/-- Independent restatement of `suzuki_finite_graph_state_error_budget`. -/
def SuzukiFiniteGraphStateErrorBudgetProp : Prop :=
  ∀ {eta eps tau_0 grid_err row_err sim_round_err synth_err : ℝ},
    0 < eta → 0 < tau_0 → 0 ≤ eps →
    eta = eps * tau_0 / 65536 →
    grid_err ≤ eta →
    row_err ≤ eta →
    sim_round_err ≤ eta / 2 →
    synth_err ≤ eta →
    suzukiFourPartBlockError grid_err row_err sim_round_err synth_err ≤ (7 / 2) * eta ∧
      (7 / 2) * eta < 4 * eta ∧
      suzukiFourPartBlockError grid_err row_err sim_round_err synth_err < 4 * eta ∧
      4 * (4 * eta) / tau_0 = eps / 4096 ∧
      eps / 4096 ≤ eps

theorem check_suzuki_finite_graph_state_error_budget :
    SuzukiFiniteGraphStateErrorBudgetProp :=
  fun heta htau heps h_eta_def h_grid h_row h_sim_round h_synth =>
    suzuki_finite_graph_state_error_budget
      heta htau heps h_eta_def h_grid h_row h_sim_round h_synth

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for `localTransportMajorant` at `q = 2, g = 1, tau = 3 / 32` (`2 q g τ = 3 / 8`)
and `localGeneratorDiskQuadratic` at `d_budget = 1, q = 2, g = 1, z_abs = 1 / 128`. -/
theorem concrete_local_transport_and_disk_at_q_2 :
    localTransportMajorant 2 1 (3 / 32) 0 = 512 / 125 ∧
      localTransportMajorant 2 1 (3 / 32) 0 ≤ 8 ∧
      localTransportMajorant 2 1 (3 / 32) 1 ≤ 192 ∧
      localTransportMajorant 2 1 (3 / 32) 2 ≤ 6144 ∧
      localGeneratorDiskQuadratic 1 2 1 (1 / 128) = 561 / 512 ∧
      localGeneratorDiskQuadratic 1 2 1 (1 / 128) ≤ 2 := by
  have h_trans := localTransportMajorant_nonneg_and_three_eighths_bounds 2 0
    (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 2 * ((2 : ℕ) : ℝ) * 1 * (3 / 32) < 1)
    (by norm_num : 2 * ((2 : ℕ) : ℝ) * 1 * (3 / 32) = 3 / 8)
  have h_disk := localGeneratorDiskQuadratic_le 2
    (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 128)
    (by norm_num : 64 * ((2 : ℕ) : ℝ) * 1 * (1 / 128) ≤ 1)
  refine ⟨h_trans.2.1, h_trans.2.2.1, by linarith [h_trans.2.2.2.1],
    by linarith [h_trans.2.2.2.2], ?_, by linarith [h_disk.2.2.2.2]⟩
  · unfold localGeneratorDiskQuadratic; norm_num

/-- Concrete consumer for bipartite graph defects (`N = 16, q = 2, E = 24, degSqSum = 48,
g = 1 / 2, omega = 1 / 4`) and Suzuki elementary count (`s = 2`). -/
theorem concrete_bipartite_defects_and_suzuki_count :
    localDefectMassUpperBound 16 2 (1 / 2) = 192 ∧
      bipartiteDefectH 24 (1 / 4) = 24 ∧
      bipartiteDefectL 48 (1 / 4) = 48 ∧
      suzukiElementaryCount 2 = 15 ∧
      3 ≤ suzukiElementaryCount 2 := by
  refine ⟨?_, ?_, ?_, rfl, by decide⟩
  · unfold localDefectMassUpperBound; norm_num
  · unfold bipartiteDefectH; norm_num
  · unfold bipartiteDefectL; norm_num

/-- Concrete consumer for the rational stage map Lipschitz bound at `x = 1, y = 2` and the
four-part Suzuki finite graph-state error budget at `eps = 1, tau_0 = 1, eta = 1 / 65536`. -/
theorem concrete_suzuki_stage_map_and_graph_state_budget :
    |suzukiStageMap 1 - suzukiStageMap 2| = 1 / 6 ∧
      |suzukiStageMap 1 - suzukiStageMap 2| ≤ (1 / 4) * |(1 : ℝ) - 2| ∧
      suzukiFourPartBlockError (1 / 65536) (1 / 65536) (1 / 131072) (1 / 65536) =
        (7 / 2) * (1 / 65536) ∧
      suzukiFourPartBlockError (1 / 65536) (1 / 65536) (1 / 131072) (1 / 65536) <
        4 * (1 / 65536) ∧
      4 * (4 * (1 / 65536 : ℝ)) / 1 = 1 / 4096 := by
  have h_lip := (suzuki_stage_map_lipschitz_and_perturbation_bound
    (p_approx := 0) (p_exact := 0) (delta_c := 0) (s_real := 1)
    (eta := 1) (T := 1) (L_s := 3) (Omega := 1)
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have h_state := suzuki_finite_graph_state_error_budget
    (by norm_num : (0 : ℝ) < 1 / 65536)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) / 65536 = 1 * 1 / 65536)
    (le_refl ((1 : ℝ) / 65536))
    (le_refl ((1 : ℝ) / 65536))
    (by norm_num : (1 : ℝ) / 131072 ≤ (1 / 65536) / 2)
    (le_refl ((1 : ℝ) / 65536))
  refine ⟨?_, h_lip, ?_, h_state.2.2.1, h_state.2.2.2.1⟩
  · unfold suzukiStageMap; norm_num
  · unfold suzukiFourPartBlockError; norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms check_localTransportMajorant_nonneg_and_three_eighths_bounds
#print axioms check_localGeneratorDiskQuadratic_le
#print axioms check_bipartite_defects_nonneg_and_zero
#print axioms check_suzukiElementaryCount_ge_three_and_step_error_le_delta
#print axioms check_suzuki_stage_map_lipschitz_and_perturbation_bound
#print axioms check_suzuki_finite_graph_state_error_budget
#print axioms concrete_local_transport_and_disk_at_q_2
#print axioms concrete_bipartite_defects_and_suzuki_count
#print axioms concrete_suzuki_stage_map_and_graph_state_budget

end QuantumAlgorithmResearchTests.LCHSLocalityProfileComparatorRegression

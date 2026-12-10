import QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline
/-!
# Commutator-Sensitive Suzuki Compositions and Geometric Patching Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSSuzukiGeometricBaselineRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `suzuki_variation_majorant_and_product_identities`. -/
def SuzukiVariationMajorantAndProductIdentitiesProp : Prop :=
  ∀ {s : ℕ}, 1 ≤ s →
    suzukiVariationMajorant 1 = 1 ∧
      1 ≤ suzukiVariationMajorant s ∧
      suzukiStageCount s * suzukiVariationMajorant s = suzukiStageVariationProduct s

theorem check_suzuki_variation_majorant_and_product_identities :
    SuzukiVariationMajorantAndProductIdentitiesProp :=
  fun hs => suzuki_variation_majorant_and_product_identities hs

/-- Independent restatement of `suzuki_step_recursion_factor_bound`. -/
def SuzukiStepRecursionFactorBoundProp : Prop :=
  ∀ {n : ℝ}, 3 ≤ n →
    (5 * n + 2) / (3 * n - 2) ≤ (5 / 3) * ((n + 3) / (n + 1))

theorem check_suzuki_step_recursion_factor_bound :
    SuzukiStepRecursionFactorBoundProp :=
  fun hn => suzuki_step_recursion_factor_bound hn

/-- Independent restatement of `suzuki_disk_transport_and_commutator_step_bounds`. -/
def SuzukiDiskTransportAndCommutatorStepBoundsProp : Prop :=
  ∀ {d_budget D D_bar q g abs_z h δ_sim stage_round_err η : ℝ} (s : ℕ),
    0 ≤ d_budget → 0 ≤ D → 0 ≤ D_bar →
    0 ≤ q → 0 ≤ g →
    32 * q * g * abs_z * D ≤ 1 →
    0 < η →
    δ_sim ≤ η / 128 →
    stage_round_err ≤ η / 128 →
    (suzukiDiskTransportSeedBound d_budget D q g abs_z ≤ (9 / 8) * d_budget * D ∧
      (9 / 8) * d_budget * D ≤ 2 * d_budget * D) ∧
      (0 ≤ suzukiCommutatorStepBound d_budget D_bar h q g s ∧
        suzukiCommutatorStepBound d_budget D_bar 0 q g s = 0) ∧
      (suzukiIdealAndRoundingSum δ_sim stage_round_err ≤ η / 64 ∧
        η / 64 < η / 2 ∧
        suzukiIdealAndRoundingSum δ_sim stage_round_err < η / 2)

theorem check_suzuki_disk_transport_and_commutator_step_bounds :
    SuzukiDiskTransportAndCommutatorStepBoundsProp :=
  fun {_ _ _ _ _ _ _ _ _ _} s hd hD hD_bar hq hg h_disk hη h_sim h_round =>
    suzuki_disk_transport_and_commutator_step_bounds s hd hD hD_bar hq hg h_disk hη h_sim h_round

/-- Independent restatement of `local_increments_tail_and_telescoping_bounds`. -/
def LocalIncrementsTailAndTelescopingBoundsProp : Prop :=
  ∀ {g_star q s t δ : ℝ} (a N ℓ : ℕ),
    0 ≤ g_star → 0 < q → 0 ≤ s → s ≤ t →
    2 * q * g_star * t ≤ 1 / 4 →
    0 < δ →
    4 * (a : ℝ) * (N : ℝ) / δ ≤ (4 : ℝ) ^ ℓ →
    (0 ≤ 2 * q * g_star * s ∧ 2 * q * g_star * s ≤ 1 / 4) ∧
      patchedAdjointTaylorTail g_star q s ℓ ≤ patchedAdjointQuarterMajorant g_star ℓ ∧
      patchedAdjointQuarterMajorant g_star ℓ * t ≤ patchedSingleIncrementBound q ℓ ∧
      (a : ℝ) * (N : ℝ) * patchedSingleIncrementBound q ℓ ≤ δ / (12 * q)

theorem check_local_increments_tail_and_telescoping_bounds :
    LocalIncrementsTailAndTelescopingBoundsProp :=
  fun {_ _ _ _ _} a N ℓ hg hq hs0 hst ht_quarter hδ h_four_ell =>
    local_increments_tail_and_telescoping_bounds a N ℓ hg hq hs0 hst ht_quarter hδ h_four_ell

/-- Independent restatement of `patched_mpf_step_and_combined_node_bounds`. -/
def PatchedMPFStepAndCombinedNodeBoundsProp : Prop :=
  ∀ {m B a N : ℕ} {δ twoAN_local_err geom_err : ℝ},
    1 ≤ m → 1 ≤ a → 1 ≤ N → 0 < δ →
    (m : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1 →
    128 * (B : ℝ) * (a : ℝ) * (N : ℝ) / δ ≤ (2 : ℝ) ^ m →
    twoAN_local_err ≤ (3 / 32) * δ →
    geom_err ≤ δ / 24 →
    patchedLocalMPFRawStepBound m ≤ 6 * (m : ℝ) * (4 : ℝ)⁻¹ ^ m ∧
      patchedLocalMPFMajorant m B ≤ 3 * δ / (64 * (a : ℝ) * (N : ℝ)) ∧
      patchedCombinedNodeError twoAN_local_err geom_err ≤ (13 / 96) * δ ∧
      (13 / 96) * δ < δ ∧
      patchedCombinedNodeError twoAN_local_err geom_err < δ

theorem check_patched_mpf_step_and_combined_node_bounds :
    PatchedMPFStepAndCombinedNodeBoundsProp :=
  fun hm ha hN hδ hm_pow h_two_m h_local h_geom =>
    patched_mpf_step_and_combined_node_bounds hm ha hN hδ hm_pow h_two_m h_local h_geom

/-- Independent restatement of `patched_graph_state_four_part_error_budget`. -/
def PatchedGraphStateFourPartErrorBudgetProp : Prop :=
  ∀ {η weighted_node_err grid_err row_err synth_err : ℝ},
    0 < η →
    weighted_node_err < η / 4 →
    grid_err ≤ η →
    row_err ≤ η →
    synth_err ≤ η →
    patchedFourPartBlockError weighted_node_err grid_err row_err synth_err < (13 / 4) * η ∧
      (13 / 4) * η < 4 * η ∧
      patchedFourPartBlockError weighted_node_err grid_err row_err synth_err < 4 * η

theorem check_patched_graph_state_four_part_error_budget :
    PatchedGraphStateFourPartErrorBudgetProp :=
  fun hη h_node h_grid h_row h_synth =>
    patched_graph_state_four_part_error_budget hη h_node h_grid h_row h_synth

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for Suzuki stage count, variation majorant, product identity at `s = 2`,
and step recursion factor at `n = 3` (`j = 2`). -/
theorem concrete_suzuki_variation_and_step_at_s_2 :
    suzukiStageCount 2 = 15 ∧
      suzukiVariationMajorant 2 = 5 / 2 ∧
      suzukiStageVariationProduct 2 = 75 / 2 ∧
      suzukiStageCount 2 * suzukiVariationMajorant 2 = suzukiStageVariationProduct 2 ∧
      ((5 * (3 : ℝ) + 2) / (3 * 3 - 2) ≤ (5 / 3) * ((3 + 3) / (3 + 1))) := by
  have h_prod := (suzuki_variation_majorant_and_product_identities (by decide : 1 ≤ 2)).2.2
  have h_rec := suzuki_step_recursion_factor_bound (by norm_num : (3 : ℝ) ≤ 3)
  refine ⟨?_, ?_, ?_, h_prod, h_rec⟩
  · unfold suzukiStageCount; norm_num
  · unfold suzukiVariationMajorant; norm_num
  · unfold suzukiStageVariationProduct; norm_num

/-- Concrete consumer for local unitary increments at `g_star = 1, q = 2, s = 1 / 16, t = 1 / 16,
a = 1, N = 16, ℓ = 3, δ = 1`. -/
theorem concrete_local_increments_at_q_2 :
    patchedAdjointTaylorTail 1 2 (1 / 16) 3 = 1 / 24 ∧
      patchedAdjointQuarterMajorant 1 3 = 1 / 24 ∧
      patchedSingleIncrementBound 2 3 = 1 / 384 ∧
      ((1 : ℕ) : ℝ) * ((16 : ℕ) : ℝ) * patchedSingleIncrementBound 2 3 ≤ (1 : ℝ) / (12 * 2) := by
  have h_inc := local_increments_tail_and_telescoping_bounds 1 16 3
    (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (le_refl ((1 : ℝ) / 16))
    (by norm_num : 2 * (2 : ℝ) * 1 * (1 / 16) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : 4 * ((1 : ℕ) : ℝ) * ((16 : ℕ) : ℝ) / 1 ≤ (4 : ℝ) ^ 3)
  refine ⟨?_, ?_, ?_, h_inc.2.2.2⟩
  · unfold patchedAdjointTaylorTail; norm_num
  · unfold patchedAdjointQuarterMajorant; norm_num
  · unfold patchedSingleIncrementBound; norm_num

/-- Concrete consumer for local MPF step bound (`m = 11, B = 1, a = 1, N = 16, δ = 1`), combined
node error (`13 / 96 < 1`), and four-part patched graph-state error budget (`η = 1`). -/
theorem concrete_patched_mpf_and_four_part_budget :
    patchedLocalMPFRawStepBound 11 ≤ 6 * ((11 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ 11 ∧
      patchedLocalMPFMajorant 11 1 ≤ 3 * (1 : ℝ) / (64 * ((1 : ℕ) : ℝ) * ((16 : ℕ) : ℝ)) ∧
      patchedCombinedNodeError (3 / 32) (1 / 24) = 13 / 96 ∧
      patchedCombinedNodeError (3 / 32) (1 / 24) < 1 ∧
      patchedFourPartBlockError (13 / 384) 1 1 1 < 4 := by
  have h_mpf := patched_mpf_step_and_combined_node_bounds
    (m := 11) (B := 1) (a := 1) (N := 16) (δ := 1)
    (twoAN_local_err := 3 / 32) (geom_err := 1 / 24)
    (by decide) (by decide) (by decide)
    (by norm_num)
    (by norm_num : ((11 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 11 ≤ 1)
    (by norm_num : 128 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * ((16 : ℕ) : ℝ) / 1 ≤ (2 : ℝ) ^ 11)
    (by norm_num) (by norm_num)
  have h_four := patched_graph_state_four_part_error_budget
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (13 : ℝ) / 384 < 1 / 4)
    (le_refl (1 : ℝ)) (le_refl (1 : ℝ)) (le_refl (1 : ℝ))
  refine ⟨h_mpf.1, h_mpf.2.1, ?_, ?_, by simpa using h_four.2.2⟩
  · unfold patchedCombinedNodeError; norm_num
  · simpa using h_mpf.2.2.2.2

/-! ## Section 3: Axiom Audit -/

#print axioms check_suzuki_variation_majorant_and_product_identities
#print axioms check_suzuki_step_recursion_factor_bound
#print axioms check_suzuki_disk_transport_and_commutator_step_bounds
#print axioms check_local_increments_tail_and_telescoping_bounds
#print axioms check_patched_mpf_step_and_combined_node_bounds
#print axioms check_patched_graph_state_four_part_error_budget
#print axioms concrete_suzuki_variation_and_step_at_s_2
#print axioms concrete_local_increments_at_q_2
#print axioms concrete_patched_mpf_and_four_part_budget

end QuantumAlgorithmResearchTests.LCHSSuzukiGeometricBaselineRegression

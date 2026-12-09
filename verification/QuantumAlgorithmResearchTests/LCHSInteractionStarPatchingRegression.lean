import QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching
/-!
# Weak-Coupling Interaction-Picture Star Patching Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSInteractionStarPatchingRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `starSupportSize_pos`. -/
def StarSupportSizePosProp : Prop :=
  ∀ Δ : ℕ, 0 < starSupportSize Δ

theorem check_starSupportSize_pos : StarSupportSizePosProp :=
  starSupportSize_pos

/-- Independent restatement of `starExpansionRatio_le_quarter`. -/
def StarExpansionRatioLeQuarterProp : Prop :=
  ∀ {Δ a : ℕ} {ω T : ℝ},
    0 ≤ ω → 0 ≤ T → 1 ≤ a →
    8 * (starSupportSize Δ : ℝ) * perSiteStarStrength Δ ω * T ≤ (a : ℝ) →
    0 ≤ starExpansionRatio Δ ω T a ∧
      starExpansionRatio Δ ω T a ≤ 1 / 4

theorem check_starExpansionRatio_le_quarter : StarExpansionRatioLeQuarterProp :=
  fun hω hT ha ha_bound => starExpansionRatio_le_quarter hω hT ha ha_bound

/-- Independent restatement of `starCutoffTail_nonneg_and_le_quarterMajorant`. -/
def StarCutoffTailNonnegAndLeQuarterMajorantProp : Prop :=
  ∀ (N : ℕ) {ω T χ : ℝ} (ℓ : ℕ),
    0 ≤ ω → 0 ≤ T → 0 ≤ χ → χ ≤ 1 / 4 →
    0 ≤ starCutoffTail N ω T χ ℓ ∧
      starCutoffTail N ω T χ ℓ ≤ starCutoffQuarterMajorant N ω T ℓ

theorem check_starCutoffTail_nonneg_and_le_quarterMajorant :
    StarCutoffTailNonnegAndLeQuarterMajorantProp :=
  fun N {_ _ _} ℓ hω hT hχ0 hχ =>
    starCutoffTail_nonneg_and_le_quarterMajorant N ℓ hω hT hχ0 hχ

/-- Independent restatement of `localBallSplitNorm_nonneg`. -/
def LocalBallSplitNormNonnegProp : Prop :=
  ∀ (B Δ : ℕ) {ω R_grid : ℝ}, 0 ≤ ω → 0 ≤ R_grid →
    0 ≤ localBallSplitNorm B Δ ω R_grid

theorem check_localBallSplitNorm_nonneg : LocalBallSplitNormNonnegProp :=
  fun B Δ {_ _} hω hR => localBallSplitNorm_nonneg B Δ hω hR

/-- Independent restatement of `static_exponentials_and_combined_node_error_bound`. -/
def StaticExponentialsAndCombinedNodeErrorBoundProp : Prop :=
  ∀ {a N : ℕ} {δ twoAN_local_err tail_err : ℝ},
    1 ≤ a → 1 ≤ N → 0 < δ →
    twoAN_local_err ≤ (3 / 32) * δ →
    tail_err ≤ δ / 12 →
    2 * (a : ℝ) * (N : ℝ) * singleStaticExpErrorBudget δ a N = (3 / 32) * δ ∧
      combinedNodeError twoAN_local_err tail_err ≤ (17 / 96) * δ ∧
      (17 / 96) * δ < δ ∧
      combinedNodeError twoAN_local_err tail_err < δ

theorem check_static_exponentials_and_combined_node_error_bound :
    StaticExponentialsAndCombinedNodeErrorBoundProp :=
  fun ha hN hδ h_local h_tail =>
    static_exponentials_and_combined_node_error_bound ha hN hδ h_local h_tail

/-- Independent restatement of `nativeGateCoreCount_pos`. -/
def NativeGateCoreCountPosProp : Prop :=
  ∀ (a N r B K_m : ℕ) {d_node : ℕ} (E : ℕ), 0 < d_node →
    0 < nativeGateCoreCount a N r B K_m d_node E

theorem check_nativeGateCoreCount_pos : NativeGateCoreCountPosProp :=
  fun a N r B K_m {_} E hd => nativeGateCoreCount_pos a N r B K_m E hd

/-- Independent restatement of `finite_state_four_part_block_error_budget`. -/
def FiniteStateFourPartBlockErrorBudgetProp : Prop :=
  ∀ {η node_err weighted_node_err grid_err row_err proj_word_err synth_err : ℝ},
    0 < η →
    node_err < finiteStateNodeDelta η →
    weighted_node_err ≤ 32 * node_err →
    grid_err ≤ η →
    row_err ≤ η →
    proj_word_err ≤ η / 32 →
    synth_err ≤ 32 * proj_word_err →
    weighted_node_err < η / 4 ∧
      synth_err ≤ η ∧
      scaledBlockTotalError weighted_node_err grid_err row_err synth_err < (13 / 4) * η ∧
      (13 / 4) * η < 4 * η ∧
      scaledBlockTotalError weighted_node_err grid_err row_err synth_err < 4 * η

theorem check_finite_state_four_part_block_error_budget :
    FiniteStateFourPartBlockErrorBudgetProp :=
  fun hη h_node h_weighted h_grid h_row h_proj h_synth =>
    finite_state_four_part_block_error_budget hη h_node h_weighted h_grid h_row h_proj h_synth

/-- Independent restatement of `weak_coupling_dyadic_bracket`. -/
def WeakCouplingDyadicBracketProp : Prop :=
  ∀ {N u v e : ℕ}, 1 ≤ N → 1 ≤ e →
    N ^ u ≤ 2 ^ (v * e) →
    2 ^ (v * (e - 1)) < N ^ u →
    (dyadicCouplingValue e) ^ v ≤ 1 / ((N : ℝ) ^ u) ∧
      1 / ((N : ℝ) ^ u) < (2 * dyadicCouplingValue e) ^ v

theorem check_weak_coupling_dyadic_bracket : WeakCouplingDyadicBracketProp :=
  fun hN he h_ge h_lt => weak_coupling_dyadic_bracket hN he h_ge h_lt

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for star parameters and geometric cutoff tail at `Δ = 3` (`q' = 4`),
`ω = 1 / 16`, `T = 1`, `a = 8`, `N = 16`, `ℓ = 2` (`radius = 5`). -/
theorem concrete_star_cutoff_at_degree_3 :
    starSupportSize 3 = 4 ∧
      starCutoffRadius 2 = 5 ∧
      starExpansionRatio 3 (1 / 16) 1 8 = 1 / 4 ∧
      starCutoffTail 16 (1 / 16) 1 (1 / 4) 2 = 1 / 24 ∧
      starCutoffQuarterMajorant 16 (1 / 16) 1 2 = 1 / 24 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold starExpansionRatio perSiteStarStrength starSupportSize sliceTime; norm_num
  · unfold starCutoffTail; norm_num
  · unfold starCutoffQuarterMajorant; norm_num

/-- Concrete consumer for combined node error and four-part scaled block error at
`a = 8`, `N = 16`, `η = 1`, `δ = finiteStateNodeDelta 1 = 1 / 128`. -/
theorem concrete_combined_node_and_block_budget :
    let δ : ℝ := finiteStateNodeDelta 1
    let node_err : ℝ := combinedNodeError ((3 / 32) * δ) (δ / 12)
    node_err = 17 / 12288 ∧
      node_err < δ ∧
      32 * node_err < (1 : ℝ) / 4 ∧
      scaledBlockTotalError (32 * node_err) 1 1 1 < 4 := by
  have h_node := static_exponentials_and_combined_node_error_bound
    (by decide : 1 ≤ 8) (by decide : 1 ≤ 16)
    (by unfold finiteStateNodeDelta; norm_num : (0 : ℝ) < finiteStateNodeDelta 1)
    (le_refl _) (le_refl _)
  have h_block := finite_state_four_part_block_error_budget
    (by norm_num : (0 : ℝ) < 1)
    h_node.2.2.2
    (le_refl _)
    (le_refl (1 : ℝ))
    (le_refl (1 : ℝ))
    (le_refl ((1 : ℝ) / 32))
    (by norm_num : (1 : ℝ) ≤ 32 * (1 / 32))
  refine ⟨?_, h_node.2.2.2, h_block.1, ?_⟩
  · unfold combinedNodeError finiteStateNodeDelta; norm_num
  · simpa using h_block.2.2.2.2

/-- Concrete consumer for the explicit dyadic weak-coupling bracket at `N = 16`, `u = 1`,
`v = 2` (`κ = 1 / 2`), and `e = 2` (`ω = 2⁻² = 1 / 4`). -/
theorem concrete_dyadic_weak_coupling_at_N_16 :
    dyadicCouplingValue 2 = 1 / 4 ∧
      (dyadicCouplingValue 2) ^ 2 ≤ 1 / ((16 : ℝ) ^ 1) ∧
      1 / ((16 : ℝ) ^ 1) < (2 * dyadicCouplingValue 2) ^ 2 := by
  have h_bracket := weak_coupling_dyadic_bracket
    (N := 16) (u := 1) (v := 2) (e := 2)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, h_bracket.1, h_bracket.2⟩
  unfold dyadicCouplingValue
  norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms check_starSupportSize_pos
#print axioms check_starExpansionRatio_le_quarter
#print axioms check_starCutoffTail_nonneg_and_le_quarterMajorant
#print axioms check_localBallSplitNorm_nonneg
#print axioms check_static_exponentials_and_combined_node_error_bound
#print axioms check_nativeGateCoreCount_pos
#print axioms check_finite_state_four_part_block_error_budget
#print axioms check_weak_coupling_dyadic_bracket
#print axioms concrete_star_cutoff_at_degree_3
#print axioms concrete_combined_node_and_block_budget
#print axioms concrete_dyadic_weak_coupling_at_N_16

end QuantumAlgorithmResearchTests.LCHSInteractionStarPatchingRegression

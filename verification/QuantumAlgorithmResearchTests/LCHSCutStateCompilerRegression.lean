import QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler
/-!
# Coloring-Input and Cut-Truncation State Compilers Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSCutStateCompilerRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `coloringSurvivalLowerBound_ge_half`. -/
def ColoringSurvivalLowerBoundGeHalfProp : Prop :=
  ∀ {N : ℕ} {ω T : ℝ}, (N : ℝ) * ω ^ 2 * T ^ 2 ≤ 1 →
    1 / 2 ≤ coloringSurvivalLowerBound N ω T

theorem check_coloringSurvivalLowerBound_ge_half :
    ColoringSurvivalLowerBoundGeHalfProp :=
  fun h_window => coloringSurvivalLowerBound_ge_half h_window

/-- Independent restatement of `coloringProductError_nonneg_and_normalized_trace_bound`. -/
def ColoringProductErrorNonnegAndNormalizedTraceBoundProp : Prop :=
  ∀ {sqrtE sqrtAadj ω T ε : ℝ} {E : ℕ},
    0 ≤ sqrtE → 0 ≤ sqrtAadj → 0 ≤ T →
    coloringProductError sqrtE sqrtAadj E ω T < ε / 8 →
    0 ≤ coloringProductError sqrtE sqrtAadj E ω T ∧
      coloringNormalizedTraceError (coloringProductError sqrtE sqrtAadj E ω T) < ε

theorem check_coloringProductError_nonneg_and_normalized_trace_bound :
    ColoringProductErrorNonnegAndNormalizedTraceBoundProp :=
  fun h_sqrtE h_sqrtAadj hT h_err =>
    coloringProductError_nonneg_and_normalized_trace_bound h_sqrtE h_sqrtAadj hT h_err

/-- Independent restatement of `excitation_compiler_error_budget`. -/
def ExcitationCompilerErrorBudgetProp : Prop :=
  ∀ (Δ d : ℕ) {trunc_err taylor_err synth_err ε : ℝ},
    0 < ε →
    trunc_err ≤ ε / 128 →
    taylor_err ≤ ε / 128 →
    synth_err ≤ ε / 128 →
    1 ≤ excitationDiagonalNormalizer Δ d ∧
      excitationUnnormalizedError trunc_err taylor_err synth_err ≤ (3 / 128) * ε ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError trunc_err taylor_err synth_err) ≤ (3 / 16) * ε ∧
      (3 / 16) * ε < ε ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError trunc_err taylor_err synth_err) < ε

theorem check_excitation_compiler_error_budget :
    ExcitationCompilerErrorBudgetProp :=
  fun Δ d {_ _ _ _} hε h_trunc h_taylor h_synth =>
    excitation_compiler_error_budget Δ d hε h_trunc h_taylor h_synth

/-- Independent restatement of `unknown_low_excitation_source_survival`. -/
def UnknownLowExcitationSourceSurvivalProp : Prop :=
  ∀ {a_0 δ_pert : ℝ}, 0 < a_0 → 0 ≤ δ_pert →
    16 * δ_pert ^ 2 ≤ a_0 ^ 2 →
    δ_pert ≤ a_0 / 4 ∧
      a_0 / 2 ≤ unknownSourceSurvivalBound a_0 δ_pert

theorem check_unknown_low_excitation_source_survival :
    UnknownLowExcitationSourceSurvivalProp :=
  fun ha0 hδ0 h_sq => unknown_low_excitation_source_survival ha0 hδ0 h_sq

/-- Independent restatement of `cut_smoothing_differential_and_tail_bounds`. -/
def CutSmoothingDifferentialAndTailBoundsProp : Prop :=
  ∀ {D_val s B_T σ_sq T : ℝ} (n R : ℕ),
    0 ≤ D_val → 0 ≤ T →
    cutDifferentialEnergyExpr D_val s n ≤ 2 * (n : ℝ) * s ^ 2 ∧
      0 < cutTwoSidedTailBound B_T σ_sq T R ∧
      cutTwoSidedTailBound B_T σ_sq T R ≤ Real.exp (B_T * σ_sq - T * (R : ℝ))

theorem check_cut_smoothing_differential_and_tail_bounds :
    CutSmoothingDifferentialAndTailBoundsProp :=
  fun {_ _ _ _ _} n R hD hT =>
    cut_smoothing_differential_and_tail_bounds n R hD hT

/-- Independent restatement of `cut_rational_selector_upper_bound`. -/
def CutRationalSelectorUpperBoundProp : Prop :=
  ∀ (H_B b_star : ℕ) {β T Z_star δ : ℝ},
    β * T ≤ Z_star →
    0 < δ →
    16 * (1 + Z_star) / δ ≤ (2 : ℝ) ^ b_star →
    cutRationalSelectorBound H_B b_star β T = (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star ∧
      cutRationalSelectorBound H_B b_star β T ≤ (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star ∧
      (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star ≤ δ / 16 ∧
      cutRationalSelectorBound H_B b_star β T ≤ δ / 16

theorem check_cut_rational_selector_upper_bound :
    CutRationalSelectorUpperBoundProp :=
  fun H_B b_star {_ _ _ _} h_betaT_le hδ hb =>
    cut_rational_selector_upper_bound H_B b_star h_betaT_le hδ hb

/-- Independent restatement of `cut_taylor_segments_oaa_bound`. -/
def CutTaylorSegmentsOAABoundProp : Prop :=
  ∀ (a J : ℕ) {δ_node : ℝ},
    0 < δ_node →
    128 * (a : ℝ) / δ_node ≤ (2 : ℝ) ^ J →
    cubicOAAPolynomial 1 = 1 ∧
      cubicOAAPolynomial (-1) = -1 ∧
      cutSegmentOAAErrorBound a J ≤ 12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J ∧
      12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J ≤ (3 / 32) * δ_node ∧
      (3 / 32) * δ_node < δ_node ∧
      cutSegmentOAAErrorBound a J < δ_node

theorem check_cut_taylor_segments_oaa_bound :
    CutTaylorSegmentsOAABoundProp :=
  fun a J {_} hδ hJ => cut_taylor_segments_oaa_bound a J hδ hJ

/-- Independent restatement of `cut_finite_state_five_part_error_budget`. -/
def CutFiniteStateFivePartErrorBudgetProp : Prop :=
  ∀ {η trunc_err weighted_node_err grid_err row_err synth_err : ℝ},
    0 < η →
    trunc_err ≤ η / 16 →
    weighted_node_err ≤ η / 4 →
    grid_err ≤ η →
    row_err ≤ η →
    synth_err ≤ η →
    cutFivePartBlockError trunc_err weighted_node_err grid_err row_err synth_err ≤ (53 / 16) * η ∧
      (53 / 16) * η < 4 * η ∧
      cutFivePartBlockError trunc_err weighted_node_err grid_err row_err synth_err < 4 * η

theorem check_cut_finite_state_five_part_error_budget :
    CutFiniteStateFivePartErrorBudgetProp :=
  fun hη h_trunc h_node h_grid h_row h_synth =>
    cut_finite_state_five_part_error_budget hη h_trunc h_node h_grid h_row h_synth

/-- Independent restatement of `channel_norm_loss_complete_square`. -/
def ChannelNormLossCompleteSquareProp : Prop :=
  ∀ {A_lam B_lam G_lam : ℝ}, 0 < A_lam → ∀ y : ℝ,
    channelNormLossQuadratic A_lam B_lam G_lam y =
        A_lam * (y - B_lam / A_lam) ^ 2 + channelNormLossMin A_lam B_lam G_lam ∧
      channelNormLossMin A_lam B_lam G_lam ≤ channelNormLossQuadratic A_lam B_lam G_lam y ∧
      channelNormLossQuadratic A_lam B_lam G_lam (B_lam / A_lam) =
        channelNormLossMin A_lam B_lam G_lam

theorem check_channel_norm_loss_complete_square :
    ChannelNormLossCompleteSquareProp :=
  fun hA y => channel_norm_loss_complete_square hA y

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for coloring survival (`N = 16, ω = 1 / 4, T = 1`), low-excitation
normalizer (`Δ = 3, d = 2`), and three-part error budget (`ε = 1`). -/
theorem concrete_coloring_survival_and_excitation_budget :
    coloringSurvivalLowerBound 16 (1 / 4) 1 = 1 / 2 ∧
      excitationDiagonalNormalizer 3 2 = 12 ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError (1 / 128) (1 / 128) (1 / 128)) = 3 / 16 ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError (1 / 128) (1 / 128) (1 / 128)) < 1 := by
  have h_exc := excitation_compiler_error_budget 3 2
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) / 128 ≤ 1 / 128)
    (by norm_num : (1 : ℝ) / 128 ≤ 1 / 128)
    (by norm_num : (1 : ℝ) / 128 ≤ 1 / 128)
  refine ⟨?_, rfl, ?_, h_exc.2.2.2.2⟩
  · unfold coloringSurvivalLowerBound; norm_num
  · unfold coloringNormalizedTraceError excitationUnnormalizedError; norm_num

/-- Concrete consumer for the rational cut selector (`H_B = 2, b_star = 5, β = 1, T = 1, Z_star = 1, δ = 1`)
and short Taylor-OAA segment error (`a = 1, J = 7, δ_node = 1`). -/
theorem concrete_cut_rational_selector_and_taylor_oaa :
    cutRationalSelectorBound 2 5 1 1 = 1 / 16 ∧
      cutRationalSelectorBound 2 5 1 1 ≤ (1 : ℝ) / 16 ∧
      cubicOAAPolynomial 1 = 1 ∧
      cutSegmentOAAErrorBound 1 7 ≤ 3 / 32 ∧
      cutSegmentOAAErrorBound 1 7 < 1 := by
  have h_sel := cut_rational_selector_upper_bound 2 5
    (by norm_num : (1 : ℝ) * 1 ≤ 1)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : 16 * (1 + (1 : ℝ)) / 1 ≤ (2 : ℝ) ^ 5)
  have h_oaa := cut_taylor_segments_oaa_bound 1 7
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : 128 * ((1 : ℕ) : ℝ) / 1 ≤ (2 : ℝ) ^ 7)
  refine ⟨?_, h_sel.2.2.2, h_oaa.1, ?_, h_oaa.2.2.2.2.2⟩
  · unfold cutRationalSelectorBound cutRationalCutoffExponent; norm_num
  · simpa using le_trans h_oaa.2.2.1 h_oaa.2.2.2.1

/-- Concrete consumer for the five-part cut state-compiler error budget (`η = 1`) and
single-channel norm-loss quadratic minimization (`A_lam = 2, B_lam = 4, G_lam = 9`). -/
theorem concrete_cut_five_part_budget_and_channel_quadratic :
    cutFivePartBlockError (1 / 16) (1 / 4) 1 1 1 = 53 / 16 ∧
      cutFivePartBlockError (1 / 16) (1 / 4) 1 1 1 < 4 ∧
      channelNormLossMin 2 4 9 = 1 ∧
      channelNormLossQuadratic 2 4 9 2 = 1 ∧
      (∀ y : ℝ, 1 ≤ channelNormLossQuadratic 2 4 9 y) := by
  have h_five := cut_finite_state_five_part_error_budget
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) / 16 ≤ 1 / 16)
    (by norm_num : (1 : ℝ) / 4 ≤ 1 / 4)
    (le_refl (1 : ℝ)) (le_refl (1 : ℝ)) (le_refl (1 : ℝ))
  have h_min_eq : channelNormLossMin 2 4 9 = 1 := by
    unfold channelNormLossMin; norm_num
  refine ⟨?_, by simpa using h_five.2.2, h_min_eq, ?_, ?_⟩
  · unfold cutFivePartBlockError; norm_num
  · unfold channelNormLossQuadratic; norm_num
  · intro y
    have h_quad := (channel_norm_loss_complete_square (B_lam := 4) (G_lam := 9)
      (by norm_num : (0 : ℝ) < 2) y).2.1
    linarith

/-! ## Section 3: Axiom Audit -/

#print axioms check_coloringSurvivalLowerBound_ge_half
#print axioms check_coloringProductError_nonneg_and_normalized_trace_bound
#print axioms check_excitation_compiler_error_budget
#print axioms check_unknown_low_excitation_source_survival
#print axioms check_cut_smoothing_differential_and_tail_bounds
#print axioms check_cut_rational_selector_upper_bound
#print axioms check_cut_taylor_segments_oaa_bound
#print axioms check_cut_finite_state_five_part_error_budget
#print axioms check_channel_norm_loss_complete_square
#print axioms concrete_coloring_survival_and_excitation_budget
#print axioms concrete_cut_rational_selector_and_taylor_oaa
#print axioms concrete_cut_five_part_budget_and_channel_quadratic

end QuantumAlgorithmResearchTests.LCHSCutStateCompilerRegression

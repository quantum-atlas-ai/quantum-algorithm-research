import QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompilerModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Coloring-Input and Cut-Truncation State Compilers

This module proves the coloring survival lower bound, product-baseline and low-excitation compiler
error budgets, unknown low-excitation source survival certificate, two-sided cut-smoothing
differential energy completion of the square and tail bounds, rational cut-selector bound,
short Taylor-OAA segment error bound, five-part general-input cut state-compiler error budget,
and single-channel norm-loss quadratic minimization from
`coloring_state_comparison.tex`
and
`cut_state_compiler.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler

/-! ## Section 1: Coloring-Input Survival, Product Baseline & Low-Excitation Compiler -/

/-- When `N ω² T² ≤ 1`, the coloring output survival lower bound satisfies
`1 / 2 ≤ coloringSurvivalLowerBound N ω T`, supplying `τ_0 = 1 / 2` without an oracle promise
(`coloring_state_comparison.tex`, Lemma `lem:coloring-survival`, lines 28–31). -/
theorem coloringSurvivalLowerBound_ge_half
    {N : ℕ} {ω T : ℝ} (h_window : (N : ℝ) * ω ^ 2 * T ^ 2 ≤ 1) :
    1 / 2 ≤ coloringSurvivalLowerBound N ω T := by
  unfold coloringSurvivalLowerBound
  linarith

/-- Nonnegativity of the product-state vector error bound `e_prod` and normalized full trace-norm
error bound `8 e_prod < ε` when `e_prod < ε / 8` (`coloring_state_comparison.tex`,
Proposition `prop:coloring-product-baseline`, lines 54–60). -/
theorem coloringProductError_nonneg_and_normalized_trace_bound
    {sqrtE sqrtAadj ω T ε : ℝ} {E : ℕ}
    (h_sqrtE : 0 ≤ sqrtE) (h_sqrtAadj : 0 ≤ sqrtAadj) (hT : 0 ≤ T)
    (h_err : coloringProductError sqrtE sqrtAadj E ω T < ε / 8) :
    0 ≤ coloringProductError sqrtE sqrtAadj E ω T ∧
      coloringNormalizedTraceError (coloringProductError sqrtE sqrtAadj E ω T) < ε := by
  refine ⟨?_, ?_⟩
  · unfold coloringProductError
    positivity
  · unfold coloringNormalizedTraceError
    linarith

/-- Low-excitation compiler normalizer positivity and three-part error budget
(`coloring_state_comparison.tex`, Lemma `lem:excitation-block-encoding` and
Theorem `thm:coloring-low-excitation-compiler`, lines 136–137 and 218–250):
when truncation, Taylor tail, and word synthesis errors are each at most `ε / 128`, their
unnormalized sum is at most `3 ε / 128`, and multiplying by the normalization factor `8` gives
full trace-norm error at most `(3 / 16) ε < ε`. -/
theorem excitation_compiler_error_budget
    (Δ d : ℕ) {trunc_err taylor_err synth_err ε : ℝ}
    (hε : 0 < ε)
    (h_trunc : trunc_err ≤ ε / 128)
    (h_taylor : taylor_err ≤ ε / 128)
    (h_synth : synth_err ≤ ε / 128) :
    1 ≤ excitationDiagonalNormalizer Δ d ∧
      excitationUnnormalizedError trunc_err taylor_err synth_err ≤ (3 / 128) * ε ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError trunc_err taylor_err synth_err) ≤ (3 / 16) * ε ∧
      (3 / 16) * ε < ε ∧
      coloringNormalizedTraceError
        (excitationUnnormalizedError trunc_err taylor_err synth_err) < ε := by
  have h_diag : 1 ≤ excitationDiagonalNormalizer Δ d := by
    unfold excitationDiagonalNormalizer
    omega
  unfold excitationUnnormalizedError coloringNormalizedTraceError
  refine ⟨h_diag, by linarith, by linarith, by linarith, by linarith⟩

/-- Rational survival lower certificate for an unknown low-excitation source
(`coloring_state_comparison.tex`, Corollary `cor:unknown-low-excitation-source`, lines 295–301):
if `0 < a_0`, `0 ≤ δ_pert`, and `16 * δ_pert ^ 2 ≤ a_0 ^ 2` (representing
`16 ω² T² N (d_0 + 1) ≤ a_0²`), then `δ_pert ≤ a_0 / 4` and the output norm lower bound
`unknownSourceSurvivalBound a_0 δ_pert = a_0 - 2 δ_pert` is at least `a_0 / 2`. -/
theorem unknown_low_excitation_source_survival
    {a_0 δ_pert : ℝ} (ha0 : 0 < a_0) (hδ0 : 0 ≤ δ_pert)
    (h_sq : 16 * δ_pert ^ 2 ≤ a_0 ^ 2) :
    δ_pert ≤ a_0 / 4 ∧
      a_0 / 2 ≤ unknownSourceSurvivalBound a_0 δ_pert := by
  unfold unknownSourceSurvivalBound
  have h_pert_le : δ_pert ≤ a_0 / 4 := by
    nlinarith
  refine ⟨h_pert_le, by linarith⟩

/-! ## Section 2: Cut Smoothing, Rational Cut Selector, Short Taylor-OAA & Cut Compiler -/

/-- Differential energy completion of the square and two-sided tail decay bound in
Lemma `lem:cut-smoothing` (`cut_state_compiler.tex`, Eqs. `eq:cut-weighted-smoothing`–`eq:cut-two-sided-tail`,
lines 34–69):
1. For `0 ≤ D_val`, any `s : ℝ` (representing `|ω| sinh(Δ t)`), and `n : ℕ`,
   `cutDifferentialEnergyExpr D_val s n = -D_val + 2 s √(2 n D_val) ≤ 2 n s²`.
2. For `0 ≤ T`, the two-sided tail bound `cutTwoSidedTailBound B_T σ_sq T R` is strictly positive
   and bounded above by `exp(B(T) σ² - T R)`. -/
theorem cut_smoothing_differential_and_tail_bounds
    {D_val s B_T σ_sq T : ℝ} (n R : ℕ)
    (hD : 0 ≤ D_val) (hT : 0 ≤ T) :
    cutDifferentialEnergyExpr D_val s n ≤ 2 * (n : ℝ) * s ^ 2 ∧
      0 < cutTwoSidedTailBound B_T σ_sq T R ∧
      cutTwoSidedTailBound B_T σ_sq T R ≤ Real.exp (B_T * σ_sq - T * (R : ℝ)) := by
  unfold cutDifferentialEnergyExpr cutTwoSidedTailBound
  have h2n_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have h_sqrt_mul :
      Real.sqrt (2 * (n : ℝ) * D_val) = Real.sqrt (2 * (n : ℝ)) * Real.sqrt D_val :=
    Real.sqrt_mul h2n_nonneg D_val
  have h_sq_D : (Real.sqrt D_val) ^ 2 = D_val := Real.sq_sqrt hD
  have h_sq_2n : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_nonneg
  have h_complete_sq :
      2 * (n : ℝ) * s ^ 2 - (-D_val + 2 * s * Real.sqrt (2 * (n : ℝ) * D_val)) =
        (Real.sqrt D_val - s * Real.sqrt (2 * (n : ℝ))) ^ 2 := by
    rw [h_sqrt_mul]
    calc
      2 * (n : ℝ) * s ^ 2 - (-D_val + 2 * s * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt D_val))
        = (Real.sqrt D_val) ^ 2 - 2 * s * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt D_val) +
            s ^ 2 * (Real.sqrt (2 * (n : ℝ))) ^ 2 := by
        rw [h_sq_D, h_sq_2n]; ring
      _ = (Real.sqrt D_val - s * Real.sqrt (2 * (n : ℝ))) ^ 2 := by ring
  have h_sq_nonneg : 0 ≤ (Real.sqrt D_val - s * Real.sqrt (2 * (n : ℝ))) ^ 2 :=
    sq_nonneg _
  have h_diff_le : -D_val + 2 * s * Real.sqrt (2 * (n : ℝ) * D_val) ≤ 2 * (n : ℝ) * s ^ 2 := by
    linarith
  have h_exp_pos : 0 < Real.exp (B_T * σ_sq - T * ((R : ℝ) + 1)) := Real.exp_pos _
  have h_exp_le :
      Real.exp (B_T * σ_sq - T * ((R : ℝ) + 1)) ≤ Real.exp (B_T * σ_sq - T * (R : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨h_diff_le, h_exp_pos, h_exp_le⟩

/-- Rational cut-selector bound (`cut_state_compiler.tex`, Proposition `prop:cut-rational-cutoff`,
lines 150–174):
when `L_* = 2 H_B + b_*`, `0 ≤ 1 + β T`, `β T ≤ Z_*`, `0 < δ`, and `16 (1 + Z_*) / δ ≤ 2^(b_*)`,
the cut-selector bound `4^(H_B) (1 + β T) 2^(-L_*)` simplifies to `(1 + β T) 2^(-b_*)` and is
at most `(1 + Z_*) 2^(-b_*) ≤ δ / 16`. -/
theorem cut_rational_selector_upper_bound
    (H_B b_star : ℕ) {β T Z_star δ : ℝ}
    (h_betaT_le : β * T ≤ Z_star)
    (hδ : 0 < δ)
    (hb : 16 * (1 + Z_star) / δ ≤ (2 : ℝ) ^ b_star) :
    cutRationalSelectorBound H_B b_star β T = (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star ∧
      cutRationalSelectorBound H_B b_star β T ≤ (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star ∧
      (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star ≤ δ / 16 ∧
      cutRationalSelectorBound H_B b_star β T ≤ δ / 16 := by
  unfold cutRationalSelectorBound cutRationalCutoffExponent
  have h_four_cancel : (4 : ℝ) ^ H_B * (2 : ℝ)⁻¹ ^ (2 * H_B) = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have h_eq :
      (4 : ℝ) ^ H_B * (1 + β * T) * (2 : ℝ)⁻¹ ^ (2 * H_B + b_star) =
        (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star := by
    rw [pow_add]
    calc
      (4 : ℝ) ^ H_B * (1 + β * T) * ((2 : ℝ)⁻¹ ^ (2 * H_B) * (2 : ℝ)⁻¹ ^ b_star)
        = ((4 : ℝ) ^ H_B * (2 : ℝ)⁻¹ ^ (2 * H_B)) * (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star := by ring
      _ = 1 * (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star := by rw [h_four_cancel]
      _ = (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star := by ring
  have h_inv_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ b_star := by positivity
  have h_step1 : (1 + β * T) * (2 : ℝ)⁻¹ ^ b_star ≤ (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star :=
    mul_le_mul_of_nonneg_right (by linarith) h_inv_nonneg
  have hb_mul : 16 * (1 + Z_star) ≤ (2 : ℝ) ^ b_star * δ :=
    (div_le_iff₀ hδ).mp hb
  have h_two_cancel : (2 : ℝ) ^ b_star * (2 : ℝ)⁻¹ ^ b_star = 1 := by
    rw [← mul_pow]
    norm_num
  have h_step2 : (1 + Z_star) * (2 : ℝ)⁻¹ ^ b_star ≤ δ / 16 := by
    have h_scaled :
        (16 * (1 + Z_star)) * (2 : ℝ)⁻¹ ^ b_star ≤ ((2 : ℝ) ^ b_star * δ) * (2 : ℝ)⁻¹ ^ b_star :=
      mul_le_mul_of_nonneg_right hb_mul h_inv_nonneg
    have h_rhs : ((2 : ℝ) ^ b_star * δ) * (2 : ℝ)⁻¹ ^ b_star = δ := by
      calc
        ((2 : ℝ) ^ b_star * δ) * (2 : ℝ)⁻¹ ^ b_star
          = ((2 : ℝ) ^ b_star * (2 : ℝ)⁻¹ ^ b_star) * δ := by ring
        _ = 1 * δ := by rw [h_two_cancel]
        _ = δ := one_mul δ
    linarith
  rw [h_eq]
  exact ⟨rfl, h_step1, h_step2, le_trans h_step1 h_step2⟩

/-- Cubic OAA unit fixed-point identities and multi-segment Taylor-OAA error bound
(`cut_state_compiler.tex`, Lemma `lem:cut-taylor-segments`, Eq. `eq:cut-taylor-parameters`,
lines 354–395):
when `0 < δ_node` and `128 a / δ_node ≤ 2^J`, the multi-segment OAA error satisfies
`cutSegmentOAAErrorBound a J = 12 a 8⁻ᴶ ≤ 12 a 2⁻ᴶ ≤ (3 / 32) δ_node < δ_node`. -/
theorem cut_taylor_segments_oaa_bound
    (a J : ℕ) {δ_node : ℝ}
    (hδ : 0 < δ_node)
    (hJ : 128 * (a : ℝ) / δ_node ≤ (2 : ℝ) ^ J) :
    cubicOAAPolynomial 1 = 1 ∧
      cubicOAAPolynomial (-1) = -1 ∧
      cutSegmentOAAErrorBound a J ≤ 12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J ∧
      12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J ≤ (3 / 32) * δ_node ∧
      (3 / 32) * δ_node < δ_node ∧
      cutSegmentOAAErrorBound a J < δ_node := by
  unfold cubicOAAPolynomial cutSegmentOAAErrorBound
  have h_pow_le : (8 : ℝ)⁻¹ ^ J ≤ (2 : ℝ)⁻¹ ^ J :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have h_step1 : 12 * (a : ℝ) * (8 : ℝ)⁻¹ ^ J ≤ 12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J :=
    mul_le_mul_of_nonneg_left h_pow_le (by positivity)
  have hJ_mul : 128 * (a : ℝ) ≤ (2 : ℝ) ^ J * δ_node :=
    (div_le_iff₀ hδ).mp hJ
  have h_inv_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ J := by positivity
  have h_two_cancel : (2 : ℝ) ^ J * (2 : ℝ)⁻¹ ^ J = 1 := by
    rw [← mul_pow]
    norm_num
  have h_step2 : 12 * (a : ℝ) * (2 : ℝ)⁻¹ ^ J ≤ (3 / 32) * δ_node := by
    have h_scaled :
        (128 * (a : ℝ)) * (2 : ℝ)⁻¹ ^ J ≤ ((2 : ℝ) ^ J * δ_node) * (2 : ℝ)⁻¹ ^ J :=
      mul_le_mul_of_nonneg_right hJ_mul h_inv_nonneg
    have h_rhs : ((2 : ℝ) ^ J * δ_node) * (2 : ℝ)⁻¹ ^ J = δ_node := by
      calc
        ((2 : ℝ) ^ J * δ_node) * (2 : ℝ)⁻¹ ^ J
          = ((2 : ℝ) ^ J * (2 : ℝ)⁻¹ ^ J) * δ_node := by ring
        _ = 1 * δ_node := by rw [h_two_cancel]
        _ = δ_node := one_mul δ_node
    linarith
  refine ⟨by norm_num, by norm_num, h_step1, h_step2, by linarith, by linarith⟩

/-- Five-part scaled physical block error budget in Theorem `thm:cut-finite-state`
(`cut_state_compiler.tex`, lines 459–470):
combining uniform cut truncation `≤ η / 16`, weighted node error `≤ η / 4`, Gaussian grid error
`≤ η`, finite-row error `≤ η`, and word synthesis error `≤ η` gives total error
`≤ (53 / 16) η < 4 η` for `0 < η`. -/
theorem cut_finite_state_five_part_error_budget
    {η trunc_err weighted_node_err grid_err row_err synth_err : ℝ}
    (hη : 0 < η)
    (h_trunc : trunc_err ≤ η / 16)
    (h_node : weighted_node_err ≤ η / 4)
    (h_grid : grid_err ≤ η)
    (h_row : row_err ≤ η)
    (h_synth : synth_err ≤ η) :
    cutFivePartBlockError trunc_err weighted_node_err grid_err row_err synth_err ≤ (53 / 16) * η ∧
      (53 / 16) * η < 4 * η ∧
      cutFivePartBlockError trunc_err weighted_node_err grid_err row_err synth_err < 4 * η := by
  unfold cutFivePartBlockError
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact algebraic completion of the square and minimization for the single-channel norm-loss
quadratic form in Proposition `prop:cut-three-path-window` (`cut_state_compiler.tex`,
lines 600–615):
for `0 < A_lam` and any `B_lam G_lam y : ℝ`,
`channelNormLossQuadratic A_lam B_lam G_lam y = A_lam (y - B_lam / A_lam)² + (G_lam - B_lam² / A_lam)`,
attaining its global minimum `channelNormLossMin A_lam B_lam G_lam = G_lam - B_lam² / A_lam` at
`y = B_lam / A_lam`. -/
theorem channel_norm_loss_complete_square
    {A_lam B_lam G_lam : ℝ} (hA : 0 < A_lam) (y : ℝ) :
    channelNormLossQuadratic A_lam B_lam G_lam y =
        A_lam * (y - B_lam / A_lam) ^ 2 + channelNormLossMin A_lam B_lam G_lam ∧
      channelNormLossMin A_lam B_lam G_lam ≤ channelNormLossQuadratic A_lam B_lam G_lam y ∧
      channelNormLossQuadratic A_lam B_lam G_lam (B_lam / A_lam) =
        channelNormLossMin A_lam B_lam G_lam := by
  unfold channelNormLossQuadratic channelNormLossMin
  have hA_ne : A_lam ≠ 0 := ne_of_gt hA
  have h_mul_div : A_lam * (B_lam / A_lam) = B_lam := mul_div_cancel₀ B_lam hA_ne
  have h_mul_sq_div : A_lam * (B_lam / A_lam) ^ 2 = B_lam ^ 2 / A_lam := by
    calc
      A_lam * (B_lam / A_lam) ^ 2
        = (A_lam * (B_lam / A_lam)) * (B_lam / A_lam) := by ring
      _ = B_lam * (B_lam / A_lam) := by rw [h_mul_div]
      _ = B_lam ^ 2 / A_lam := by ring
  have h_ident :
      A_lam * y ^ 2 - 2 * B_lam * y + G_lam =
        A_lam * (y - B_lam / A_lam) ^ 2 + (G_lam - B_lam ^ 2 / A_lam) := by
    calc
      A_lam * y ^ 2 - 2 * B_lam * y + G_lam
        = A_lam * y ^ 2 - 2 * (A_lam * (B_lam / A_lam)) * y + G_lam := by rw [h_mul_div]
      _ = A_lam * (y - B_lam / A_lam) ^ 2 + G_lam - A_lam * (B_lam / A_lam) ^ 2 := by ring
      _ = A_lam * (y - B_lam / A_lam) ^ 2 + (G_lam - B_lam ^ 2 / A_lam) := by
        rw [h_mul_sq_div]; ring
  have h_sq_nonneg : 0 ≤ A_lam * (y - B_lam / A_lam) ^ 2 := by positivity
  have h_at_min :
      A_lam * (B_lam / A_lam) ^ 2 - 2 * B_lam * (B_lam / A_lam) + G_lam =
        G_lam - B_lam ^ 2 / A_lam := by
    rw [h_mul_sq_div]
    ring
  refine ⟨h_ident, by linarith, h_at_min⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.CutStateCompiler

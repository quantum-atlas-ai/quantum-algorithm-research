import QuantumAlgorithmResearch.LCHSCommutatorScaling.CoherentBlocksModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindow
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Listed Coherent Frequency Blocks with a Common Decay Rate — Theorems

This module proves the substantive statements of Section `sec:coherent-blocks`
(`coherent_blocks.tex`):
1. Direct-sum conditioning and coherent norm sandwich (`blocks:conditioning`).
2. Shared rational parameter bounds and joint dyadic window sandwich
   (`blocks:shared-parameters` and `blocks:window`).
3. Attenuation flag identities and $J$-independent block error decomposition
   (`blocks:attenuation` and `blocks:native-error`).
4. Block-dependent decay exponential conditioning obstruction (`blocks:different-decays`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-! ## 1. Direct-Sum Block Conditioning (`blocks:conditioning`) -/

/-- Every block radius `R j` is bounded above by `maxBlockRadius R`. -/
theorem le_maxBlockRadius {J : ℕ} (R : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
    R j ≤ maxBlockRadius R :=
  Finset.le_sup' R (Finset.mem_univ j)

/-- If every block radius satisfies `1 ≤ R j`, then `1 ≤ maxBlockRadius R`. -/
theorem one_le_maxBlockRadius {J : ℕ} {R : Fin (J + 1) → ℝ}
    (hR : ∀ j : Fin (J + 1), 1 ≤ R j) :
    1 ≤ maxBlockRadius R :=
  (hR 0).trans (le_maxBlockRadius R 0)

/-- If every block radius satisfies `1 ≤ R j`, then `1 ≤ jointBlockConditionFactor R`. -/
theorem one_le_jointBlockConditionFactor {J : ℕ} {R : Fin (J + 1) → ℝ}
    (hR : ∀ j : Fin (J + 1), 1 ≤ R j) :
    1 ≤ jointBlockConditionFactor R := by
  unfold jointBlockConditionFactor
  nlinarith [one_le_maxBlockRadius hR]

/-- Coherent direct-sum norm sandwich (`blocks:conditioning`, lines 38–44):
if each block `j` obeys `(R j)⁻¹ ^ 2 * normSqX j ≤ normSqF j ≤ (R j) ^ 2 * normSqX j`
with `1 ≤ R j` and `0 ≤ normSqX j`, then the total squared norm across all `J + 1` blocks obeys
`(maxBlockRadius R)⁻¹ ^ 2 * (∑ j, normSqX j) ≤ ∑ j, normSqF j ≤ jointBlockConditionFactor R * (∑ j, normSqX j)`. -/
theorem coherent_direct_sum_norm_sandwich {J : ℕ} {R normSqX normSqF : Fin (J + 1) → ℝ}
    (hR : ∀ j : Fin (J + 1), 1 ≤ R j)
    (hX : ∀ j : Fin (J + 1), 0 ≤ normSqX j)
    (h_block : ∀ j : Fin (J + 1),
      (R j)⁻¹ ^ 2 * normSqX j ≤ normSqF j ∧ normSqF j ≤ (R j) ^ 2 * normSqX j) :
    (maxBlockRadius R)⁻¹ ^ 2 * (∑ j : Fin (J + 1), normSqX j) ≤
      ∑ j : Fin (J + 1), normSqF j ∧
    (∑ j : Fin (J + 1), normSqF j) ≤
      jointBlockConditionFactor R * (∑ j : Fin (J + 1), normSqX j) := by
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hRj_pos : 0 < R j := lt_of_lt_of_le one_pos (hR j)
    have hRj_le : R j ≤ maxBlockRadius R := le_maxBlockRadius R j
    have h_inv_le : (maxBlockRadius R)⁻¹ ≤ (R j)⁻¹ :=
      inv_anti₀ hRj_pos hRj_le
    have h_max_pos : 0 < maxBlockRadius R := lt_of_lt_of_le one_pos (one_le_maxBlockRadius hR)
    have h_sq_le : (maxBlockRadius R)⁻¹ ^ 2 ≤ (R j)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr h_max_pos.le) h_inv_le 2
    exact (mul_le_mul_of_nonneg_right h_sq_le (hX j)).trans (h_block j).1
  · unfold jointBlockConditionFactor
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hRj_nonneg : 0 ≤ R j := by linarith [hR j]
    have hRj_le : R j ≤ maxBlockRadius R := le_maxBlockRadius R j
    have h_sq_le : (R j) ^ 2 ≤ (maxBlockRadius R) ^ 2 :=
      pow_le_pow_left₀ hRj_nonneg hRj_le 2
    exact (h_block j).2.trans (mul_le_mul_of_nonneg_right h_sq_le (hX j))

/-! ## 2. Shared Coherent-Block Rational Parameters & Window Sandwich (`blocks:window`) -/

/-- Every block norm proxy `blockNormProxy c₀ c₁ d' j` is at most `sharedMaxNormProxy c₀ c₁ d'`. -/
theorem le_sharedMaxNormProxy {J : ℕ} (c₀ c₁ d' : Fin (J + 1) → ℚ) (j : Fin (J + 1)) :
    blockNormProxy c₀ c₁ d' j ≤ sharedMaxNormProxy c₀ c₁ d' :=
  Finset.le_sup' (blockNormProxy c₀ c₁ d') (Finset.mem_univ j)

/-- Every block pointwise proxy `rationalPointwiseProxy (d' j)` is at most `sharedMaxPointwiseProxy d'`. -/
theorem le_sharedMaxPointwiseProxy {J : ℕ} (d' : Fin (J + 1) → ℚ) (j : Fin (J + 1)) :
    rationalPointwiseProxy (d' j) ≤ sharedMaxPointwiseProxy d' :=
  Finset.le_sup' (fun i => rationalPointwiseProxy (d' i)) (Finset.mem_univ j)

/-- Lower bound `maxBlockRadius R ≤ (sharedMaxPointwiseProxy d' : ℝ)` when each block `j`
has `|(d' j : ℝ) - γ₂ j| ≤ 1 / 8` and `R j = sharpGramRadius (γ₂ j)`
(`coherent_blocks.tex`, Eq. `blocks:window`). -/
theorem maxBlockRadius_le_sharedMaxPointwiseProxy {J : ℕ}
    {γ₂ R : Fin (J + 1) → ℝ} {d' : Fin (J + 1) → ℚ}
    (hR_eq : ∀ j : Fin (J + 1), R j = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (γ₂ j))
    (hd' : ∀ j : Fin (J + 1), |(d' j : ℝ) - γ₂ j| ≤ 1 / 8) :
    maxBlockRadius R ≤ (sharedMaxPointwiseProxy d' : ℝ) := by
  unfold maxBlockRadius
  rw [Finset.sup'_le_iff]
  intro j _
  rw [hR_eq j]
  have h1 := sharpGramRadius_le_rationalPointwiseProxy (γ₂ j) (d' j) (hd' j)
  have h2 : (rationalPointwiseProxy (d' j) : ℝ) ≤ (sharedMaxPointwiseProxy d' : ℝ) := by
    exact_mod_cast le_sharedMaxPointwiseProxy d' j
  exact h1.trans h2

/-- Upper bound `(sharedMaxPointwiseProxy d' : ℝ) ≤ (9 / 4) * maxBlockRadius R`
(`coherent_blocks.tex`, Eq. `blocks:window`). -/
theorem sharedMaxPointwiseProxy_le_nine_fourths_maxBlockRadius {J : ℕ}
    {γ₂ R : Fin (J + 1) → ℝ} {d' : Fin (J + 1) → ℚ}
    (hR_eq : ∀ j : Fin (J + 1), R j = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (γ₂ j))
    (hd' : ∀ j : Fin (J + 1), |(d' j : ℝ) - γ₂ j| ≤ 1 / 8) :
    (sharedMaxPointwiseProxy d' : ℝ) ≤ (9 / 4) * maxBlockRadius R := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (J + 1) => rationalPointwiseProxy (d' j))
  have h_eq : sharedMaxPointwiseProxy d' = rationalPointwiseProxy (d' j₀) := hj₀
  rw [h_eq]
  have h1 := rationalPointwiseProxy_le_nine_fourths_sharpGramRadius (γ₂ j₀) (d' j₀) (hd' j₀)
  rw [← hR_eq j₀] at h1
  have h2 : R j₀ ≤ maxBlockRadius R := le_maxBlockRadius R j₀
  linarith

/-- Lower bound `7 / 8 ≤ (sharedMaxNormProxy c₀ c₁ d' : ℝ)` when block `0` (or all blocks)
lies on the unit hyperboloid with `pointwiseCoefficientError ≤ 1 / 8`. -/
theorem seven_eighths_le_sharedMaxNormProxy {J : ℕ}
    {γ₀ γ₁ γ₂ : Fin (J + 1) → ℝ} {c₀ c₁ d' : Fin (J + 1) → ℚ}
    (hhyp : ∀ j : Fin (J + 1), (γ₀ j) ^ 2 + (γ₁ j) ^ 2 - (γ₂ j) ^ 2 = 1)
    (herr : ∀ j : Fin (J + 1),
      pointwiseCoefficientError (γ₀ j) (γ₁ j) (γ₂ j) (c₀ j) (c₁ j) (d' j) ≤ 1 / 8) :
    (7 / 8 : ℝ) ≤ (sharedMaxNormProxy c₀ c₁ d' : ℝ) := by
  have h0 := seven_eighths_le_rationalNormProxy
    (γ₀ 0) (γ₁ 0) (γ₂ 0) (c₀ 0) (c₁ 0) (d' 0) (hhyp 0) (herr 0)
  have h_le : (blockNormProxy c₀ c₁ d' 0 : ℝ) ≤ (sharedMaxNormProxy c₀ c₁ d' : ℝ) := by
    exact_mod_cast le_sharedMaxNormProxy c₀ c₁ d' 0
  exact h0.trans h_le

/-- Upper bound `(sharedMaxNormProxy c₀ c₁ d' : ℝ) ≤ 2 * maxBlockRadius R`
(`coherent_blocks.tex`, Eq. `blocks:window`). -/
theorem sharedMaxNormProxy_le_two_maxBlockRadius {J : ℕ}
    {γ₀ γ₁ γ₂ R : Fin (J + 1) → ℝ} {c₀ c₁ d' : Fin (J + 1) → ℚ}
    (hR_eq : ∀ j : Fin (J + 1), R j = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (γ₂ j))
    (hhyp : ∀ j : Fin (J + 1), (γ₀ j) ^ 2 + (γ₁ j) ^ 2 - (γ₂ j) ^ 2 = 1)
    (herr : ∀ j : Fin (J + 1),
      pointwiseCoefficientError (γ₀ j) (γ₁ j) (γ₂ j) (c₀ j) (c₁ j) (d' j) ≤ 1 / 8) :
    (sharedMaxNormProxy c₀ c₁ d' : ℝ) ≤ 2 * maxBlockRadius R := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (blockNormProxy c₀ c₁ d')
  have h_eq : sharedMaxNormProxy c₀ c₁ d' = blockNormProxy c₀ c₁ d' j₀ := hj₀
  rw [h_eq]
  have h1 := rationalNormProxy_le_two_sharpGramRadius
    (γ₀ j₀) (γ₁ j₀) (γ₂ j₀) (c₀ j₀) (c₁ j₀) (d' j₀) (hhyp j₀) (herr j₀)
  rw [← hR_eq j₀] at h1
  have h2 : R j₀ ≤ maxBlockRadius R := le_maxBlockRadius R j₀
  unfold blockNormProxy
  linarith

/-- Complete joint window sandwich (Eq. `blocks:window`):
under the hyperboloid and `≤ 1 / 8` coefficient-error hypotheses on all blocks,
`R_* ≤ R̂ ≤ (9 / 4) R_*`, `7 / 8 ≤ α ≤ 2 R_*`, and `4 α R_* ≤ M < 36 χ_*`. -/
theorem sharedCoherentWindow_sandwich {J : ℕ}
    {γ₀ γ₁ γ₂ R : Fin (J + 1) → ℝ} {c₀ c₁ d' : Fin (J + 1) → ℚ}
    (hR_eq : ∀ j : Fin (J + 1), R j = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (γ₂ j))
    (hhyp : ∀ j : Fin (J + 1), (γ₀ j) ^ 2 + (γ₁ j) ^ 2 - (γ₂ j) ^ 2 = 1)
    (herr : ∀ j : Fin (J + 1),
      pointwiseCoefficientError (γ₀ j) (γ₁ j) (γ₂ j) (c₀ j) (c₁ j) (d' j) ≤ 1 / 8) :
    maxBlockRadius R ≤ (sharedMaxPointwiseProxy d' : ℝ) ∧
    (sharedMaxPointwiseProxy d' : ℝ) ≤ (9 / 4) * maxBlockRadius R ∧
    (7 / 8 : ℝ) ≤ (sharedMaxNormProxy c₀ c₁ d' : ℝ) ∧
    (sharedMaxNormProxy c₀ c₁ d' : ℝ) ≤ 2 * maxBlockRadius R ∧
    4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * maxBlockRadius R ≤
      (sharedCoherentWindow c₀ c₁ d' : ℝ) ∧
    (sharedCoherentWindow c₀ c₁ d' : ℝ) < 36 * jointBlockConditionFactor R := by
  have hd' : ∀ j : Fin (J + 1), |(d' j : ℝ) - γ₂ j| ≤ 1 / 8 := fun j =>
    (abs_c2_sub_le_pointwiseCoefficientError (γ₀ j) (γ₁ j) (γ₂ j) (c₀ j) (c₁ j) (d' j)).trans (herr j)
  have hR_le_hat := maxBlockRadius_le_sharedMaxPointwiseProxy hR_eq hd'
  have hhat_le := sharedMaxPointwiseProxy_le_nine_fourths_maxBlockRadius hR_eq hd'
  have hα_ge := seven_eighths_le_sharedMaxNormProxy hhyp herr
  have hα_le := sharedMaxNormProxy_le_two_maxBlockRadius hR_eq hhyp herr
  have hR_ge_one : 1 ≤ maxBlockRadius R :=
    one_le_maxBlockRadius (fun j => by rw [hR_eq j]; exact sharpGramRadius_ge_one (γ₂ j))
  have hM_ge_ratio :
      4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * (sharedMaxPointwiseProxy d' : ℝ) ≤
        (sharedCoherentWindow c₀ c₁ d' : ℝ) := by
    have hq : sharedCoherentWindowRatio c₀ c₁ d' ≤
        (2 : ℚ) ^ sharedCoherentWindowBits c₀ c₁ d' :=
      rational_precision_bits_bound (sharedCoherentWindowRatio c₀ c₁ d')
    have hR : (sharedCoherentWindowRatio c₀ c₁ d' : ℝ) ≤
        (sharedCoherentWindow c₀ c₁ d' : ℝ) := by
      unfold sharedCoherentWindow
      exact_mod_cast hq
    unfold sharedCoherentWindowRatio at hR
    push_cast at hR
    exact hR
  have hM_lower :
      4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * maxBlockRadius R ≤
        (sharedCoherentWindow c₀ c₁ d' : ℝ) := by
    have h1 : 4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * maxBlockRadius R ≤
        4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * (sharedMaxPointwiseProxy d' : ℝ) := by
      apply mul_le_mul_of_nonneg_left hR_le_hat
      linarith
    exact h1.trans hM_ge_ratio
  have h_ratio_gt_one : (1 : ℚ) < sharedCoherentWindowRatio c₀ c₁ d' := by
    have hR_cast : (1 : ℝ) < (sharedCoherentWindowRatio c₀ c₁ d' : ℝ) := by
      unfold sharedCoherentWindowRatio
      push_cast
      nlinarith
    exact_mod_cast hR_cast
  have hM_lt_two_ratio :
      (sharedCoherentWindow c₀ c₁ d' : ℝ) <
        8 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * (sharedMaxPointwiseProxy d' : ℝ) := by
    have hq : ((sharedCoherentWindow c₀ c₁ d' : ℕ) : ℚ) <
        2 * sharedCoherentWindowRatio c₀ c₁ d' :=
      pow_rationalPrecisionBits_lt_two_mul h_ratio_gt_one
    have hR : (sharedCoherentWindow c₀ c₁ d' : ℝ) <
        (2 * sharedCoherentWindowRatio c₀ c₁ d' : ℚ) := by
      exact_mod_cast hq
    unfold sharedCoherentWindowRatio at hR
    push_cast at hR
    linarith
  have hM_upper :
      (sharedCoherentWindow c₀ c₁ d' : ℝ) < 36 * jointBlockConditionFactor R := by
    unfold jointBlockConditionFactor
    have hprod :
        (sharedMaxNormProxy c₀ c₁ d' : ℝ) * (sharedMaxPointwiseProxy d' : ℝ) ≤
          (2 * maxBlockRadius R) * ((9 / 4) * maxBlockRadius R) :=
      mul_le_mul hα_le hhat_le (by linarith) (by linarith)
    linarith
  exact ⟨hR_le_hat, hhat_le, hα_ge, hα_le, hM_lower, hM_upper⟩

/-! ## 3. Attenuation Flag Identity & Uniform $J$-Independent Block Error -/

/-- For `0 ≤ β ≤ α` and `0 < α`, the attenuation parameter `q = 1 - (β / α)²` lies in `[0, 1]`
and its complementary square-root amplitude equals `β / α`
(`coherent_blocks.tex`, Eq. `blocks:attenuation`). -/
theorem blockAttenuationParam_mem_Icc_and_sqrt {β α : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hα : 0 < α) :
    0 ≤ blockAttenuationParam β α ∧
    blockAttenuationParam β α ≤ 1 ∧
    Real.sqrt (1 - blockAttenuationParam β α) = β / α := by
  unfold blockAttenuationParam
  have h_ratio_nonneg : 0 ≤ β / α := div_nonneg hβ0 hα.le
  have h_ratio_le_one : β / α ≤ 1 := (div_le_one hα).mpr hβα
  have h_sq_le_one : (β / α) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (β / α)]
  refine ⟨by linarith, by linarith [sq_nonneg (β / α)], ?_⟩
  have h_sub : 1 - (1 - (β / α) ^ 2) = (β / α) ^ 2 := by ring
  rw [h_sub, Real.sqrt_sq h_ratio_nonneg]

/-- Reversing the attenuation parameter by using `(β / α)²` in place of `blockAttenuationParam β α`
suppresses any maximal block `β = α` to zero amplitude instead of amplitude `1`
(`coherent_blocks.tex`, lines 120–123). -/
theorem wrongAttenuation_suppresses_maximal_block {α : ℝ} (hα : 0 < α) :
    Real.sqrt (1 - (α / α) ^ 2) = 0 ∧
    Real.sqrt (1 - blockAttenuationParam α α) = 1 := by
  have hne : α ≠ 0 := hα.ne'
  constructor
  · rw [div_self hne]
    norm_num
  · have h := (blockAttenuationParam_mem_Icc_and_sqrt hα.le le_rfl hα).2.2
    rw [div_self hne] at h
    exact h

/-- Single-block error decomposition bound (`coherent_blocks.tex`, Eq. `blocks:native-error`):
`α * err_att * norm_Aj + β_j * err_A + err_G ≤ δ + 160 * α * 2^{-b}`. -/
theorem blockErrorBudget_le_delta_add_precision
    {α err_att norm_Aj β_j err_A err_G δ : ℝ} {b : ℕ}
    (hα : 0 < α) (_hβ0 : 0 ≤ β_j) (hβα : β_j ≤ α)
    (_hatt0 : 0 ≤ err_att) (hatt : err_att ≤ 32 * (2 : ℝ)⁻¹ ^ b)
    (hAj0 : 0 ≤ norm_Aj) (hAj1 : norm_Aj ≤ 1)
    (hA0 : 0 ≤ err_A) (hA : err_A ≤ 128 * (2 : ℝ)⁻¹ ^ b)
    (hG : err_G ≤ δ) :
    blockErrorBudget α err_att norm_Aj β_j err_A err_G ≤
      δ + 160 * α * (2 : ℝ)⁻¹ ^ b := by
  unfold blockErrorBudget
  have h_term1 : α * err_att * norm_Aj ≤ 32 * α * (2 : ℝ)⁻¹ ^ b := by
    have h1 : err_att * norm_Aj ≤ (32 * (2 : ℝ)⁻¹ ^ b) * 1 :=
      mul_le_mul hatt hAj1 hAj0 (by positivity)
    calc
      α * err_att * norm_Aj = α * (err_att * norm_Aj) := by ring
      _ ≤ α * ((32 * (2 : ℝ)⁻¹ ^ b) * 1) := mul_le_mul_of_nonneg_left h1 hα.le
      _ = 32 * α * (2 : ℝ)⁻¹ ^ b := by ring
  have h_term2 : β_j * err_A ≤ 128 * α * (2 : ℝ)⁻¹ ^ b := by
    calc
      β_j * err_A ≤ α * (128 * (2 : ℝ)⁻¹ ^ b) :=
        mul_le_mul hβα hA hA0 hα.le
      _ = 128 * α * (2 : ℝ)⁻¹ ^ b := by ring
  linarith

/-- Uniform $J$-independent block error bound (`coherent_blocks.tex`, Eq. `blocks:native-error`):
when `δ ≤ ε₀ / (8 * R_bar)` and `1280 * α * R_bar / ε₀ ≤ 2 ^ b`,
`blockErrorBudget α err_att norm_Aj β_j err_A err_G ≤ ε₀ / (4 * R_bar)`. -/
theorem uniform_block_error_bound_independent_of_J
    {α err_att norm_Aj β_j err_A err_G δ ε₀ R_bar : ℝ} {b : ℕ}
    (hα : 0 < α) (hε₀ : 0 < ε₀) (hR_bar : 0 < R_bar)
    (hβ0 : 0 ≤ β_j) (hβα : β_j ≤ α)
    (hatt0 : 0 ≤ err_att) (hatt : err_att ≤ 32 * (2 : ℝ)⁻¹ ^ b)
    (hAj0 : 0 ≤ norm_Aj) (hAj1 : norm_Aj ≤ 1)
    (hA0 : 0 ≤ err_A) (hA : err_A ≤ 128 * (2 : ℝ)⁻¹ ^ b)
    (hG : err_G ≤ δ)
    (hδ : δ ≤ ε₀ / (8 * R_bar))
    (hb : 1280 * α * R_bar / ε₀ ≤ (2 : ℝ) ^ b) :
    blockErrorBudget α err_att norm_Aj β_j err_A err_G ≤ ε₀ / (4 * R_bar) := by
  have h_decomp := blockErrorBudget_le_delta_add_precision
    hα hβ0 hβα hatt0 hatt hAj0 hAj1 hA0 hA hG
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h_inv_eq : (2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ b = 1 := by
    rw [inv_pow, inv_mul_cancel₀ h2b_pos.ne']
  have h_mul : 1280 * α * R_bar ≤ (2 : ℝ) ^ b * ε₀ :=
    (div_le_iff₀ hε₀).mp hb
  have h_prec : 160 * α * (2 : ℝ)⁻¹ ^ b ≤ ε₀ / (8 * R_bar) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * R_bar)]
    have h_scale :
        (160 * α * (2 : ℝ)⁻¹ ^ b) * (8 * R_bar) * (2 : ℝ) ^ b ≤
          ε₀ * (2 : ℝ) ^ b := by
      calc
        (160 * α * (2 : ℝ)⁻¹ ^ b) * (8 * R_bar) * (2 : ℝ) ^ b
          = (1280 * α * R_bar) * ((2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ b) := by ring
        _ = 1280 * α * R_bar := by rw [h_inv_eq, mul_one]
        _ ≤ (2 : ℝ) ^ b * ε₀ := h_mul
        _ = ε₀ * (2 : ℝ) ^ b := by ring
    exact le_of_mul_le_mul_right h_scale h2b_pos
  have h_quarter : ε₀ / (8 * R_bar) + ε₀ / (8 * R_bar) = ε₀ / (4 * R_bar) := by
    have h8 : (8 : ℝ) * R_bar = 2 * (4 * R_bar) := by ring
    rw [h8, ← div_div, ← div_div]
    ring
  linarith

/-- Multi-block consumer of `uniform_block_error_bound_independent_of_J`:
for any number of blocks `J + 1`, if each block `j : Fin (J + 1)` obeys the local error estimates,
then every block satisfies `blockErrorBudget ≤ ε₀ / (4 * R_bar)` with no factor of `J + 1`. -/
theorem all_blocks_error_bound_independent_of_J {J : ℕ}
    {α δ ε₀ R_bar : ℝ} {b : ℕ}
    {err_att norm_Aj β_j err_A err_G : Fin (J + 1) → ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε₀) (hR_bar : 0 < R_bar)
    (hβ0 : ∀ j, 0 ≤ β_j j) (hβα : ∀ j, β_j j ≤ α)
    (hatt0 : ∀ j, 0 ≤ err_att j) (hatt : ∀ j, err_att j ≤ 32 * (2 : ℝ)⁻¹ ^ b)
    (hAj0 : ∀ j, 0 ≤ norm_Aj j) (hAj1 : ∀ j, norm_Aj j ≤ 1)
    (hA0 : ∀ j, 0 ≤ err_A j) (hA : ∀ j, err_A j ≤ 128 * (2 : ℝ)⁻¹ ^ b)
    (hG : ∀ j, err_G j ≤ δ)
    (hδ : δ ≤ ε₀ / (8 * R_bar))
    (hb : 1280 * α * R_bar / ε₀ ≤ (2 : ℝ) ^ b) :
    ∀ j : Fin (J + 1),
      blockErrorBudget α (err_att j) (norm_Aj j) (β_j j) (err_A j) (err_G j) ≤
        ε₀ / (4 * R_bar) := fun j =>
  uniform_block_error_bound_independent_of_J
    hα hε₀ hR_bar (hβ0 j) (hβα j) (hatt0 j) (hatt j) (hAj0 j) (hAj1 j) (hA0 j) (hA j) (hG j) hδ hb

/-! ## 4. Block-Dependent Decay Exponential Obstruction (`blocks:different-decays`) -/

/-- If every block radius satisfies `1 ≤ R i`, then the pairwise multi-decay conditioning
satisfies `exp ((a k - a j) * t) ≤ multiDecayBlockConditioning a R t j k`
(`coherent_blocks.tex`, Proposition `blocks:different-decays`). -/
theorem exp_le_multiDecayBlockConditioning {K : ℕ} {a R : Fin (K + 1) → ℝ}
    (hR : ∀ i : Fin (K + 1), 1 ≤ R i) (t : ℝ) (j k : Fin (K + 1)) :
    Real.exp ((a k - a j) * t) ≤ multiDecayBlockConditioning a R t j k := by
  unfold multiDecayBlockConditioning
  have h1 : 1 ≤ R j * R k := by
    nlinarith [hR j, hR k]
  calc
    Real.exp ((a k - a j) * t) = Real.exp ((a k - a j) * t) * 1 := by ring
    _ ≤ Real.exp ((a k - a j) * t) * (R j * R k) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = Real.exp ((a k - a j) * t) * R j * R k := by ring

/-- Concrete two-block rational witness `a = ![1, 2]`, `ω = ![2, 3]` for Proposition
`blocks:different-decays`: each block's individual oscillatory condition factor is bounded
(`3` and `5`), while the joint two-block conditioning grows at least as `exp t`. -/
theorem two_block_different_decay_obstruction {R : Fin 2 → ℝ}
    (hR : ∀ i : Fin 2, 1 ≤ R i) (t : ℝ) :
    oscillatoryBlockConditionFactor (![1, 2] 0) (![2, 3] 0) = 3 ∧
    oscillatoryBlockConditionFactor (![1, 2] 0) (![2, 3] 0) ≤ 3 ∧
    oscillatoryBlockConditionFactor (![1, 2] 1) (![2, 3] 1) = 5 ∧
    oscillatoryBlockConditionFactor (![1, 2] 1) (![2, 3] 1) ≤ 5 ∧
    Real.exp t ≤ multiDecayBlockConditioning ![1, 2] R t 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold oscillatoryBlockConditionFactor; norm_num
  · unfold oscillatoryBlockConditionFactor; norm_num
  · unfold oscillatoryBlockConditionFactor; norm_num
  · unfold oscillatoryBlockConditionFactor; norm_num
  · have h := exp_le_multiDecayBlockConditioning (a := ![1, 2]) hR t 0 1
    have hdiff : ((![1, 2] : Fin 2 → ℝ) 1 - (![1, 2] : Fin 2 → ℝ) 0) * t = t := by
      norm_num
    rw [hdiff] at h
    exact h

/-- Companion witness from the proof of Proposition `blocks:different-decays`
(`a = ![3 / 4, 4 / 3]`, `ω = ![5 / 4, 5 / 3]`): the individual oscillatory condition factors
are `4` and `9`, while the joint conditioning is at least `exp ((7 / 12) * t)`. -/
theorem text_two_block_different_decay_obstruction {R : Fin 2 → ℝ}
    (hR : ∀ i : Fin 2, 1 ≤ R i) (t : ℝ) :
    oscillatoryBlockConditionFactor (3 / 4) (5 / 4) = 4 ∧
    oscillatoryBlockConditionFactor (4 / 3) (5 / 3) = 9 ∧
    Real.exp ((7 / 12 : ℝ) * t) ≤
      multiDecayBlockConditioning ![3 / 4, 4 / 3] R t 0 1 := by
  refine ⟨by unfold oscillatoryBlockConditionFactor; norm_num,
          by unfold oscillatoryBlockConditionFactor; norm_num, ?_⟩
  have h := exp_le_multiDecayBlockConditioning (a := ![3 / 4, 4 / 3]) hR t 0 1
  have hdiff :
      ((![3 / 4, 4 / 3] : Fin 2 → ℝ) 1 - (![3 / 4, 4 / 3] : Fin 2 → ℝ) 0) * t =
        (7 / 12 : ℝ) * t := by
    norm_num
  rw [hdiff] at h
  exact h

end QuantumAlgorithmResearch.LCHSCommutatorScaling

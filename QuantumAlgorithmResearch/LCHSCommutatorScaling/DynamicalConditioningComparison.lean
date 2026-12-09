import QuantumAlgorithmResearch.LCHSCommutatorScaling.DynamicalConditioningComparisonModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Dynamical Conditioning, Preparation-Query Characterization, and Positive-Scale LCU Comparison

This module formalizes:
1. Known unitary SVD dilation, dyadic window query upper bounds, and two-sided preparation-query
   characterization (`sections/dynamical_conditioning.tex` and `sections/query_lower_bound.tex`),
2. Spectral and Jordan block polynomial/exponential dynamical conditioning
   (`sections/dynamical_conditioning.tex`, Subsection 1.3),
3. Positive common-scale LCU invariance and single-copy optimal worst-case success probability
   (`sections/comparison.tex`)
from the research draft of the source repository.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Known Unitary Dilation & Preparation-Query Characterization -/

/-- SVD dilation identity `s² + (√(1 - s²))² = 1` (`0 ≤ √(1 - s²) ≤ 1`) and one-shot success
probability lower bound `‖C ψ‖² ≥ χ⁻² > 0` in Lemma `dyn:known-dilation`
(`dynamical_conditioning.tex`, lines 31–64). -/
theorem svdDilation_complement_and_success_bound
    {s σ_min σ_max χ norm_C_psi : ℝ}
    (_hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hσ_min : 0 < σ_min) (hσ_le : σ_min ≤ σ_max)
    (hχ : χ = σ_max / σ_min) (hC : σ_min / σ_max ≤ norm_C_psi) :
    (0 ≤ svdDilationComplement s ∧
      svdDilationComplement s ≤ 1 ∧
      s ^ 2 + (svdDilationComplement s) ^ 2 = 1) ∧
      (1 ≤ χ ∧ 0 < 1 / χ ^ 2 ∧ 1 / χ ^ 2 ≤ norm_C_psi ^ 2) := by
  unfold svdDilationComplement
  have h_sub_nonneg : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have h_sqrt_le : Real.sqrt (1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have h_sq_sum : s ^ 2 + (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt h_sub_nonneg]
    ring
  have hχ_ge : 1 ≤ χ := by
    rw [hχ]
    exact (one_le_div hσ_min).mpr hσ_le
  have hχ_pos : 0 < χ := by linarith
  have h_inv_eq : 1 / χ = σ_min / σ_max := by
    rw [hχ, one_div_div]
  have h_inv_le : 1 / χ ≤ norm_C_psi := h_inv_eq ▸ hC
  have h_inv_sq : (1 / χ) ^ 2 ≤ norm_C_psi ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_inv_le 2
  rw [one_div_pow] at h_inv_sq
  exact ⟨⟨h_sqrt_nonneg, h_sqrt_le, h_sq_sum⟩, ⟨hχ_ge, by positivity, h_inv_sq⟩⟩

/-- Dyadic window expected query upper bound `((M_win + 1) / 2) E[T] ≤ 4 (M_win + 1) ≤ 12 χ`,
per-attempt query cap `2 M_win - 1 < 4 χ`, and 8-attempt failure bound `(7 / 8)^8 < 1 / 2` in
Theorem `dyn:general-query-upper` (`dynamical_conditioning.tex`, lines 117–170). -/
theorem dyadicWindow_expected_and_capped_queries
    {χ M_win E_T : ℝ}
    (hχ1 : 1 ≤ χ) (_hχM : χ ≤ M_win) (hM2 : M_win < 2 * χ)
    (_hET0 : 0 ≤ E_T) (hET8 : E_T ≤ 8) :
    expectedPreparationQueries M_win E_T ≤ 4 * (M_win + 1) ∧
      4 * (M_win + 1) ≤ 12 * χ ∧
      expectedPreparationQueries M_win E_T ≤ 12 * χ ∧
      perAttemptQueryCap M_win < 4 * χ ∧
      (7 / 8 : ℝ) ^ 8 < 1 / 2 := by
  unfold expectedPreparationQueries perAttemptQueryCap
  have hM_pos : 0 ≤ (M_win + 1) / 2 := by linarith
  have h_exp_le : (M_win + 1) / 2 * E_T ≤ 4 * (M_win + 1) := by nlinarith
  refine ⟨h_exp_le, by linarith, by linarith, by linarith, by norm_num⟩

/-- Two-sided preparation-query characterization bounds
`0 < ((1 - ζ)² (1 - ε)² / 12) χ ≤ χ / 12 ≤ 12 χ` and bounded-execution lower bound
`0 < (p_0 (1 - ε) / 2) χ` (`dynamical_conditioning.tex`, Corollary `dyn:query-characterization`;
`query_lower_bound.tex`, Theorem `query:condition-lower`). -/
theorem twoSidedQueryCharacterization_bounds
    {ζ ε χ p_0 : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hχ1 : 1 ≤ χ) (hp0 : 0 < p_0) :
    0 < queryCharacterizationLowerBound ζ ε χ ∧
      queryCharacterizationLowerBound ζ ε χ ≤ χ / 12 ∧
      χ / 12 ≤ 12 * χ ∧
      0 < queryBoundedLowerBound p_0 ε χ := by
  unfold queryCharacterizationLowerBound queryBoundedLowerBound
  have h1ζ : 0 < 1 - ζ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have h1ζ_sq : (1 - ζ) ^ 2 ≤ 1 := by nlinarith
  have h1ε_sq : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have h_prod_le : (1 - ζ) ^ 2 * (1 - ε) ^ 2 ≤ 1 := by
    calc
      (1 - ζ) ^ 2 * (1 - ε) ^ 2 ≤ 1 * 1 :=
        mul_le_mul h1ζ_sq h1ε_sq (sq_nonneg _) (by norm_num)
      _ = 1 := mul_one 1
  have h_char_pos : 0 < (1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12 * χ := by positivity
  have h_char_le : (1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12 * χ ≤ χ / 12 := by
    have h_mul := mul_le_mul_of_nonneg_right h_prod_le (by positivity : 0 ≤ χ / 12)
    linarith
  have h_bounded_pos : 0 < p_0 * (1 - ε) / 2 * χ := by positivity
  refine ⟨h_char_pos, h_char_le, by linarith, h_bounded_pos⟩

/-- **Main Theorem 1 (Known Unitary Dilation & Two-Sided Preparation-Query Characterization)**:
Combines Lemma `dyn:known-dilation`, Theorem `dyn:general-query-upper`,
Corollary `dyn:query-characterization`, and Theorem `query:condition-lower`
(`dynamical_conditioning.tex`, lines 31–202; `query_lower_bound.tex`, lines 12–48). -/
theorem knownDilationAndQueryCharacterization_bounds
    {s σ_min σ_max χ norm_C_psi M_win E_T ζ ε p_0 : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hσ_min : 0 < σ_min) (hσ_le : σ_min ≤ σ_max)
    (hχ : χ = σ_max / σ_min) (hC : σ_min / σ_max ≤ norm_C_psi)
    (hχM : χ ≤ M_win) (hM2 : M_win < 2 * χ)
    (hET0 : 0 ≤ E_T) (hET8 : E_T ≤ 8)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hp0 : 0 < p_0) :
    (0 ≤ svdDilationComplement s ∧
      svdDilationComplement s ≤ 1 ∧
      s ^ 2 + (svdDilationComplement s) ^ 2 = 1) ∧
      (1 ≤ χ ∧ 0 < 1 / χ ^ 2 ∧ 1 / χ ^ 2 ≤ norm_C_psi ^ 2) ∧
      (expectedPreparationQueries M_win E_T ≤ 4 * (M_win + 1) ∧
        4 * (M_win + 1) ≤ 12 * χ ∧
        expectedPreparationQueries M_win E_T ≤ 12 * χ ∧
        perAttemptQueryCap M_win < 4 * χ ∧
        (7 / 8 : ℝ) ^ 8 < 1 / 2) ∧
      (0 < queryCharacterizationLowerBound ζ ε χ ∧
        queryCharacterizationLowerBound ζ ε χ ≤ χ / 12 ∧
        χ / 12 ≤ 12 * χ ∧
        0 < queryBoundedLowerBound p_0 ε χ) := by
  have h_svd := svdDilation_complement_and_success_bound hs0 hs1 hσ_min hσ_le hχ hC
  have h_win := dyadicWindow_expected_and_capped_queries h_svd.2.1 hχM hM2 hET0 hET8
  have h_char := twoSidedQueryCharacterization_bounds hε0 hε1 hζ0 hζ1 h_svd.2.1 hp0
  exact ⟨h_svd.1, h_svd.2, h_win, h_char⟩

/-! ## Section 2: Spectral & Jordan Block Dynamical Conditioning (`dynamical_conditioning.tex`) -/

/-- For every integer `s ≥ 1` and `t ≥ 0`, the Jordan block polynomial lower envelope satisfies
`(1 / (2^(s - 1) (s - 1)!)) (1 + t)^(s - 1) ≤ max(1, t^(s - 1) / (s - 1)!)` across the entire
half-line `[0, ∞)` (`dynamical_conditioning.tex`, Theorem `dyn:jordan-growth`, lines 272–280). -/
theorem jordanBlockPolyLower_le_entryEnvelope
    {s : ℕ} {t : ℝ} (_hs : 1 ≤ s) (ht : 0 ≤ t) :
    0 < jordanBlockLowerConst s ∧
      jordanBlockPolyLower s t ≤ jordanBlockEntryEnvelope s t := by
  unfold jordanBlockPolyLower jordanBlockLowerConst jordanBlockEntryEnvelope
  have h_fac_pos : 0 < (Nat.factorial (s - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (s - 1))
  have h_fac_ge1 : (1 : ℝ) ≤ (Nat.factorial (s - 1) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos (s - 1))
  have h_denom_pos : 0 < (2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ) := by positivity
  have h_const_pos : 0 < 1 / ((2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ)) := by positivity
  refine ⟨h_const_pos, ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have h_pow_le : (1 + t) ^ (s - 1) ≤ (2 : ℝ) ^ (s - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (s - 1)
    have h_le_denom : (1 + t) ^ (s - 1) ≤ (2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ) := by
      have h_mul :
          (2 : ℝ) ^ (s - 1) * 1 ≤ (2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left h_fac_ge1 (by positivity)
      linarith
    have h_le_one :
        1 / ((2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ)) * (1 + t) ^ (s - 1) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one h_denom_pos]
      exact h_le_denom
    exact le_trans h_le_one (le_max_left _ _)
  · have h_pow_le : (1 + t) ^ (s - 1) ≤ (2 * t) ^ (s - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (s - 1)
    rw [mul_pow] at h_pow_le
    have h_le_term :
        1 / ((2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ)) * (1 + t) ^ (s - 1) ≤
          t ^ (s - 1) / (Nat.factorial (s - 1) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ h_denom_pos h_fac_pos]
      have h_mul := mul_le_mul_of_nonneg_right h_pow_le (le_of_lt h_fac_pos)
      linarith
    exact le_trans h_le_term (le_max_right _ _)

/-- Similarity conditioning sandwich: if `K_S⁻¹ ‖e^(t J)‖ ≤ ‖e^(t A)‖ ≤ K_S ‖e^(t J)‖` and
`K_S⁻¹ ‖e^(-t J)‖ ≤ ‖e^(-t A)‖ ≤ K_S ‖e^(-t J)‖`, then
`K_S⁻² ‖e^(t J)‖ ‖e^(-t J)‖ ≤ cond_2(e^(t A)) ≤ K_S² ‖e^(t J)‖ ‖e^(-t J)‖`
(`dynamical_conditioning.tex`, lines 301–314). -/
theorem similarityConditionSandwich_and_product
    {K_S norm_J_pos norm_J_neg norm_A_pos norm_A_neg : ℝ}
    (hKS : 1 ≤ K_S)
    (hJp : 0 ≤ norm_J_pos) (hJn : 0 ≤ norm_J_neg)
    (hAp_lb : K_S⁻¹ * norm_J_pos ≤ norm_A_pos)
    (hAp_ub : norm_A_pos ≤ K_S * norm_J_pos)
    (hAn_lb : K_S⁻¹ * norm_J_neg ≤ norm_A_neg)
    (hAn_ub : norm_A_neg ≤ K_S * norm_J_neg) :
    K_S⁻¹ ^ 2 * (norm_J_pos * norm_J_neg) ≤ norm_A_pos * norm_A_neg ∧
      norm_A_pos * norm_A_neg ≤ K_S ^ 2 * (norm_J_pos * norm_J_neg) := by
  have hKS_pos : 0 < K_S := by linarith
  have hAp_nonneg : 0 ≤ norm_A_pos := le_trans (by positivity) hAp_lb
  have hAn_nonneg : 0 ≤ norm_A_neg := le_trans (by positivity) hAn_lb
  have h_lb_mul := mul_le_mul hAp_lb hAn_lb (by positivity) hAp_nonneg
  have h_ub_mul := mul_le_mul hAp_ub hAn_ub hAn_nonneg (by positivity)
  refine ⟨by linarith [show (K_S⁻¹ * norm_J_pos) * (K_S⁻¹ * norm_J_neg) =
      K_S⁻¹ ^ 2 * (norm_J_pos * norm_J_neg) by ring],
    by linarith [show (K_S * norm_J_pos) * (K_S * norm_J_neg) =
      K_S ^ 2 * (norm_J_pos * norm_J_neg) by ring]⟩

/-- Diagonalizable equal-real-part specialization (`m_+ = m_- = 1`, `e^((α_+ - α_-) t) = 1`):
the dynamical condition bounds are time-independent constants `K_S⁻² a_1²` and `K_S² b_1²`
(`dynamical_conditioning.tex`, Corollary `dyn:bounded-conditioning`, lines 316–336). -/
theorem diagonalizableEqualRealPart_uniform_bound
    (K_S a_plus a_minus b_plus b_minus t : ℝ) :
    dynamicalConditionLower K_S a_plus a_minus 1 t 1 1 =
      K_S⁻¹ ^ 2 * a_plus * a_minus ∧
      dynamicalConditionUpper K_S b_plus b_minus 1 t 1 1 =
        K_S ^ 2 * b_plus * b_minus := by
  unfold dynamicalConditionLower dynamicalConditionUpper
  refine ⟨by ring, by ring⟩

/-- **Main Theorem 2 (Spectral & Jordan Block Dynamical Conditioning)**:
Combines the Jordan block polynomial envelope inequality on `[0, ∞)`, the similarity conditioning
sandwich for `cond_2(e^(t A))`, and the time-independent specialization for diagonalizable
generators with equal eigenvalue real parts (`dynamical_conditioning.tex`, lines 231–360). -/
theorem spectralAndJordanDynamicalConditioning_bounds
    {s : ℕ} {t K_S norm_J_pos norm_J_neg norm_A_pos norm_A_neg a_plus a_minus b_plus b_minus : ℝ}
    (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hKS : 1 ≤ K_S)
    (hJp : 0 ≤ norm_J_pos) (hJn : 0 ≤ norm_J_neg)
    (hAp_lb : K_S⁻¹ * norm_J_pos ≤ norm_A_pos)
    (hAp_ub : norm_A_pos ≤ K_S * norm_J_pos)
    (hAn_lb : K_S⁻¹ * norm_J_neg ≤ norm_A_neg)
    (hAn_ub : norm_A_neg ≤ K_S * norm_J_neg) :
    (0 < jordanBlockLowerConst s ∧
      jordanBlockPolyLower s t ≤ jordanBlockEntryEnvelope s t) ∧
      (K_S⁻¹ ^ 2 * (norm_J_pos * norm_J_neg) ≤ norm_A_pos * norm_A_neg ∧
        norm_A_pos * norm_A_neg ≤ K_S ^ 2 * (norm_J_pos * norm_J_neg)) ∧
      (dynamicalConditionLower K_S a_plus a_minus 1 t 1 1 =
        K_S⁻¹ ^ 2 * a_plus * a_minus ∧
        dynamicalConditionUpper K_S b_plus b_minus 1 t 1 1 =
          K_S ^ 2 * b_plus * b_minus) :=
  ⟨jordanBlockPolyLower_le_entryEnvelope hs ht,
    similarityConditionSandwich_and_product hKS hJp hJn hAp_lb hAp_ub hAn_lb hAn_ub,
    diagonalizableEqualRealPart_uniform_bound K_S a_plus a_minus b_plus b_minus t⟩

/-! ## Section 3: Positive Common-Scale LCU Invariance & Single-Copy Optimum (`comparison.tex`) -/

/-- Invariance of normalized LCU weights `(λ |c_j|) / (λ β) = |c_j| / β` and one-shot LCU success
probability `(λ ‖A ψ‖)² / (λ β)² = ‖A ψ‖² / β²` under any positive scalar factor `λ > 0`
(`comparison.tex`, Proposition `comparison:scale-invariance`, lines 46–60). -/
theorem positiveCommonScale_lcu_invariance
    {lam_scale : ℝ} (c_abs norm_A_psi β : ℝ) (hlam : 0 < lam_scale) :
    normalizedLCUWeight (lam_scale * c_abs) (lam_scale * β) = normalizedLCUWeight c_abs β ∧
      lcuSuccessProbability (lam_scale * norm_A_psi) (lam_scale * β) =
        lcuSuccessProbability norm_A_psi β := by
  unfold normalizedLCUWeight lcuSuccessProbability
  have hlam_ne : lam_scale ≠ 0 := ne_of_gt hlam
  have hlam2_ne : lam_scale ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
  refine ⟨mul_div_mul_left c_abs β hlam_ne, ?_⟩
  rw [mul_pow, mul_pow, mul_div_mul_left (norm_A_psi ^ 2) (β ^ 2) hlam2_ne]

/-- Reciprocal identity `R_t · (√(1 + x²) - |x|) = 1`, radius sandwich `1 ≤ R_t ≤ κ = (ω + a) / ν`,
and single-copy optimal probability bounds `κ⁻⁴ ≤ R_t⁻⁴ ≤ 1` when `|x| ≤ a / ν` and
`ω² - a² = ν² > 0` (`comparison.tex`, Theorem `cp:optimal`, lines 215–236). -/
theorem singleCopyRadius_reciprocal_and_bounds
    {a ω ν κ x : ℝ}
    (ha : 0 ≤ a) (hω : a < ω) (hν : 0 < ν)
    (h_disp : ω ^ 2 - a ^ 2 = ν ^ 2) (hκ : κ = (ω + a) / ν)
    (hx : |x| ≤ a / ν) :
    singleCopyRadius x * singleCopyRadiusConj x = 1 ∧
      (1 ≤ singleCopyRadius x ∧ singleCopyRadius x ≤ κ) ∧
      (1 / κ ^ 4 ≤ singleCopyOptimalProb x ∧ singleCopyOptimalProb x ≤ 1) := by
  unfold singleCopyOptimalProb singleCopyRadius singleCopyRadiusConj
  have h1x2 : 0 ≤ 1 + x ^ 2 := by positivity
  have h_prod : (Real.sqrt (1 + x ^ 2) + |x|) * (Real.sqrt (1 + x ^ 2) - |x|) = 1 := by
    calc
      (Real.sqrt (1 + x ^ 2) + |x|) * (Real.sqrt (1 + x ^ 2) - |x|)
        = (Real.sqrt (1 + x ^ 2)) ^ 2 - |x| ^ 2 := by ring
      _ = (1 + x ^ 2) - x ^ 2 := by rw [Real.sq_sqrt h1x2, sq_abs]
      _ = 1 := by ring
  have h_sqrt_ge1 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have h_R_ge1 : 1 ≤ Real.sqrt (1 + x ^ 2) + |x| := by
    linarith [abs_nonneg x]
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hx_sq : x ^ 2 ≤ (a / ν) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h_one_plus : 1 + x ^ 2 ≤ (ω / ν) ^ 2 := by
    have h_id : 1 + (a / ν) ^ 2 = (ω / ν) ^ 2 := by
      rw [div_pow, div_pow, one_add_div (pow_ne_zero 2 hν_ne)]
      congr 1
      linarith
    linarith
  have hω_pos : 0 < ω := by linarith
  have h_sqrt_le : Real.sqrt (1 + x ^ 2) ≤ ω / ν := by
    calc
      Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((ω / ν) ^ 2) := Real.sqrt_le_sqrt h_one_plus
      _ = ω / ν := Real.sqrt_sq (by positivity)
  have h_R_le_κ : Real.sqrt (1 + x ^ 2) + |x| ≤ κ := by
    rw [hκ, add_div]
    linarith
  have h_R4_ge1 : 1 ≤ (Real.sqrt (1 + x ^ 2) + |x|) ^ 4 := one_le_pow₀ h_R_ge1
  have h_R4_le_κ4 : (Real.sqrt (1 + x ^ 2) + |x|) ^ 4 ≤ κ ^ 4 :=
    pow_le_pow_left₀ (by linarith) h_R_le_κ 4
  have h_prob_lb : 1 / κ ^ 4 ≤ 1 / (Real.sqrt (1 + x ^ 2) + |x|) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) h_R4_le_κ4
  have h_prob_ub : 1 / (Real.sqrt (1 + x ^ 2) + |x|) ^ 4 ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h_R4_ge1
  exact ⟨h_prod, ⟨h_R_ge1, h_R_le_κ⟩, ⟨h_prob_lb, h_prob_ub⟩⟩

/-- Exact attainment `R_t = κ = (ω + a) / ν` and `p*(t) = κ⁻⁴` when `|x| = a / ν` (e.g. at
`t = π / (2 ν)`, `comparison.tex`, lines 231–236). -/
theorem singleCopyRadius_at_extremum_eq_kappa
    {a ω ν κ x : ℝ}
    (ha : 0 ≤ a) (hω : a < ω) (hν : 0 < ν)
    (h_disp : ω ^ 2 - a ^ 2 = ν ^ 2) (hκ : κ = (ω + a) / ν)
    (hx_eq : |x| = a / ν) :
    singleCopyRadius x = κ ∧ singleCopyOptimalProb x = 1 / κ ^ 4 := by
  unfold singleCopyOptimalProb singleCopyRadius
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  have hω_pos : 0 < ω := by linarith
  have hx_sq : x ^ 2 = (a / ν) ^ 2 := by
    rw [← sq_abs, hx_eq]
  have h_one_plus : 1 + x ^ 2 = (ω / ν) ^ 2 := by
    rw [hx_sq, div_pow, div_pow, one_add_div (pow_ne_zero 2 hν_ne)]
    congr 1
    linarith
  have h_R_eq : Real.sqrt (1 + x ^ 2) + |x| = κ := by
    rw [h_one_plus, Real.sqrt_sq (by positivity), hx_eq, hκ, add_div]
  refine ⟨h_R_eq, by rw [h_R_eq]⟩

/-- **Main Theorem 3 (Positive Common-Scale LCU Invariance & Single-Copy Optimal Success)**:
Combines Proposition `comparison:scale-invariance`, Theorem `cp:optimal`, and the family
single-copy optimum `inf_{t ≥ 0} p*(t) = κ⁻⁴` (`comparison.tex`, lines 46–103 and 193–240). -/
theorem positiveScaleInvarianceAndSingleCopyOptimum_bounds
    {lam_scale a ω ν κ x x_ext : ℝ} (c_abs norm_A_psi β : ℝ)
    (hlam : 0 < lam_scale)
    (ha : 0 ≤ a) (hω : a < ω) (hν : 0 < ν)
    (h_disp : ω ^ 2 - a ^ 2 = ν ^ 2) (hκ : κ = (ω + a) / ν)
    (hx : |x| ≤ a / ν) (hx_ext : |x_ext| = a / ν) :
    (normalizedLCUWeight (lam_scale * c_abs) (lam_scale * β) = normalizedLCUWeight c_abs β ∧
      lcuSuccessProbability (lam_scale * norm_A_psi) (lam_scale * β) =
        lcuSuccessProbability norm_A_psi β) ∧
      (singleCopyRadius x * singleCopyRadiusConj x = 1 ∧
        (1 ≤ singleCopyRadius x ∧ singleCopyRadius x ≤ κ) ∧
        (1 / κ ^ 4 ≤ singleCopyOptimalProb x ∧ singleCopyOptimalProb x ≤ 1)) ∧
      (singleCopyRadius x_ext = κ ∧ singleCopyOptimalProb x_ext = 1 / κ ^ 4) :=
  ⟨positiveCommonScale_lcu_invariance c_abs norm_A_psi β hlam,
    singleCopyRadius_reciprocal_and_bounds ha hω hν h_disp hκ hx,
    singleCopyRadius_at_extremum_eq_kappa ha hω hν h_disp hκ hx_ext⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

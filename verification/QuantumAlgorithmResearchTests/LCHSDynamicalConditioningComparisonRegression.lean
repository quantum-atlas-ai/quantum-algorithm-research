import QuantumAlgorithmResearch.LCHSCommutatorScaling.DynamicalConditioningComparison
/-!
# LCHS Dynamical Conditioning, Preparation-Query Characterization, and Positive-Scale LCU Comparison Regression

This regression module verifies the public declarations, independent `Prop` restatements,
concrete numerical consumers, and axiom footprints for
`QuantumAlgorithmResearch.LCHSCommutatorScaling` (`DynamicalConditioningComparisonModel.lean` and
`DynamicalConditioningComparison.lean`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.DynamicalConditioningComparisonRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Independent `Prop` Restatements of All 12 Theorems -/

example :
    ∀ {s σ_min σ_max χ norm_C_psi : ℝ},
      0 ≤ s → s ≤ 1 →
      0 < σ_min → σ_min ≤ σ_max →
      χ = σ_max / σ_min → σ_min / σ_max ≤ norm_C_psi →
        (0 ≤ svdDilationComplement s ∧
          svdDilationComplement s ≤ 1 ∧
          s ^ 2 + (svdDilationComplement s) ^ 2 = 1) ∧
          (1 ≤ χ ∧ 0 < 1 / χ ^ 2 ∧ 1 / χ ^ 2 ≤ norm_C_psi ^ 2) :=
  @svdDilation_complement_and_success_bound

example :
    ∀ {χ M_win E_T : ℝ},
      1 ≤ χ → χ ≤ M_win → M_win < 2 * χ →
      0 ≤ E_T → E_T ≤ 8 →
        expectedPreparationQueries M_win E_T ≤ 4 * (M_win + 1) ∧
          4 * (M_win + 1) ≤ 12 * χ ∧
          expectedPreparationQueries M_win E_T ≤ 12 * χ ∧
          perAttemptQueryCap M_win < 4 * χ ∧
          (7 / 8 : ℝ) ^ 8 < 1 / 2 :=
  @dyadicWindow_expected_and_capped_queries

example :
    ∀ {ζ ε χ p_0 : ℝ},
      0 ≤ ε → ε < 1 → 0 < ζ → ζ < 1 →
      1 ≤ χ → 0 < p_0 →
        0 < queryCharacterizationLowerBound ζ ε χ ∧
          queryCharacterizationLowerBound ζ ε χ ≤ χ / 12 ∧
          χ / 12 ≤ 12 * χ ∧
          0 < queryBoundedLowerBound p_0 ε χ :=
  @twoSidedQueryCharacterization_bounds

example :
    ∀ {s σ_min σ_max χ norm_C_psi M_win E_T ζ ε p_0 : ℝ},
      0 ≤ s → s ≤ 1 →
      0 < σ_min → σ_min ≤ σ_max →
      χ = σ_max / σ_min → σ_min / σ_max ≤ norm_C_psi →
      χ ≤ M_win → M_win < 2 * χ →
      0 ≤ E_T → E_T ≤ 8 →
      0 ≤ ε → ε < 1 → 0 < ζ → ζ < 1 →
      0 < p_0 →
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
            0 < queryBoundedLowerBound p_0 ε χ) :=
  @knownDilationAndQueryCharacterization_bounds

example :
    ∀ {s : ℕ} {t : ℝ}, 1 ≤ s → 0 ≤ t →
      0 < jordanBlockLowerConst s ∧
        jordanBlockPolyLower s t ≤ jordanBlockEntryEnvelope s t :=
  @jordanBlockPolyLower_le_entryEnvelope

example :
    ∀ {K_S norm_J_pos norm_J_neg norm_A_pos norm_A_neg : ℝ},
      1 ≤ K_S →
      0 ≤ norm_J_pos → 0 ≤ norm_J_neg →
      K_S⁻¹ * norm_J_pos ≤ norm_A_pos →
      norm_A_pos ≤ K_S * norm_J_pos →
      K_S⁻¹ * norm_J_neg ≤ norm_A_neg →
      norm_A_neg ≤ K_S * norm_J_neg →
        K_S⁻¹ ^ 2 * (norm_J_pos * norm_J_neg) ≤ norm_A_pos * norm_A_neg ∧
          norm_A_pos * norm_A_neg ≤ K_S ^ 2 * (norm_J_pos * norm_J_neg) :=
  @similarityConditionSandwich_and_product

example :
    ∀ (K_S a_plus a_minus b_plus b_minus t : ℝ),
      dynamicalConditionLower K_S a_plus a_minus 1 t 1 1 =
        K_S⁻¹ ^ 2 * a_plus * a_minus ∧
        dynamicalConditionUpper K_S b_plus b_minus 1 t 1 1 =
          K_S ^ 2 * b_plus * b_minus :=
  diagonalizableEqualRealPart_uniform_bound

example :
    ∀ {s : ℕ} {t K_S norm_J_pos norm_J_neg norm_A_pos norm_A_neg a_plus a_minus b_plus b_minus : ℝ},
      1 ≤ s → 0 ≤ t →
      1 ≤ K_S →
      0 ≤ norm_J_pos → 0 ≤ norm_J_neg →
      K_S⁻¹ * norm_J_pos ≤ norm_A_pos →
      norm_A_pos ≤ K_S * norm_J_pos →
      K_S⁻¹ * norm_J_neg ≤ norm_A_neg →
      norm_A_neg ≤ K_S * norm_J_neg →
        (0 < jordanBlockLowerConst s ∧
          jordanBlockPolyLower s t ≤ jordanBlockEntryEnvelope s t) ∧
          (K_S⁻¹ ^ 2 * (norm_J_pos * norm_J_neg) ≤ norm_A_pos * norm_A_neg ∧
            norm_A_pos * norm_A_neg ≤ K_S ^ 2 * (norm_J_pos * norm_J_neg)) ∧
          (dynamicalConditionLower K_S a_plus a_minus 1 t 1 1 =
            K_S⁻¹ ^ 2 * a_plus * a_minus ∧
            dynamicalConditionUpper K_S b_plus b_minus 1 t 1 1 =
              K_S ^ 2 * b_plus * b_minus) :=
  @spectralAndJordanDynamicalConditioning_bounds

example :
    ∀ {lam_scale : ℝ} (c_abs norm_A_psi β : ℝ), 0 < lam_scale →
      normalizedLCUWeight (lam_scale * c_abs) (lam_scale * β) = normalizedLCUWeight c_abs β ∧
        lcuSuccessProbability (lam_scale * norm_A_psi) (lam_scale * β) =
          lcuSuccessProbability norm_A_psi β :=
  @positiveCommonScale_lcu_invariance

example :
    ∀ {a ω ν κ x : ℝ},
      0 ≤ a → a < ω → 0 < ν →
      ω ^ 2 - a ^ 2 = ν ^ 2 → κ = (ω + a) / ν →
      |x| ≤ a / ν →
        singleCopyRadius x * singleCopyRadiusConj x = 1 ∧
          (1 ≤ singleCopyRadius x ∧ singleCopyRadius x ≤ κ) ∧
          (1 / κ ^ 4 ≤ singleCopyOptimalProb x ∧ singleCopyOptimalProb x ≤ 1) :=
  @singleCopyRadius_reciprocal_and_bounds

example :
    ∀ {a ω ν κ x : ℝ},
      0 ≤ a → a < ω → 0 < ν →
      ω ^ 2 - a ^ 2 = ν ^ 2 → κ = (ω + a) / ν →
      |x| = a / ν →
        singleCopyRadius x = κ ∧ singleCopyOptimalProb x = 1 / κ ^ 4 :=
  @singleCopyRadius_at_extremum_eq_kappa

example :
    ∀ {lam_scale a ω ν κ x x_ext : ℝ} (c_abs norm_A_psi β : ℝ),
      0 < lam_scale →
      0 ≤ a → a < ω → 0 < ν →
      ω ^ 2 - a ^ 2 = ν ^ 2 → κ = (ω + a) / ν →
      |x| ≤ a / ν → |x_ext| = a / ν →
        (normalizedLCUWeight (lam_scale * c_abs) (lam_scale * β) = normalizedLCUWeight c_abs β ∧
          lcuSuccessProbability (lam_scale * norm_A_psi) (lam_scale * β) =
            lcuSuccessProbability norm_A_psi β) ∧
          (singleCopyRadius x * singleCopyRadiusConj x = 1 ∧
            (1 ≤ singleCopyRadius x ∧ singleCopyRadius x ≤ κ) ∧
            (1 / κ ^ 4 ≤ singleCopyOptimalProb x ∧ singleCopyOptimalProb x ≤ 1)) ∧
          (singleCopyRadius x_ext = κ ∧ singleCopyOptimalProb x_ext = 1 / κ ^ 4) :=
  @positiveScaleInvarianceAndSingleCopyOptimum_bounds

/-! ## Concrete Numerical Consumers -/

theorem consumer_known_dilation_and_queries :
    (0 ≤ svdDilationComplement (3 / 5) ∧
      svdDilationComplement (3 / 5) ≤ 1 ∧
      (3 / 5 : ℝ) ^ 2 + (svdDilationComplement (3 / 5)) ^ 2 = 1) ∧
      ((1 : ℝ) ≤ 3 ∧ 0 < 1 / (3 : ℝ) ^ 2 ∧ 1 / (3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) ∧
      (expectedPreparationQueries 4 6 ≤ 4 * (4 + 1) ∧
        4 * ((4 : ℝ) + 1) ≤ 12 * 3 ∧
        expectedPreparationQueries 4 6 ≤ 12 * 3 ∧
        perAttemptQueryCap 4 < 4 * 3 ∧
        (7 / 8 : ℝ) ^ 8 < 1 / 2) ∧
      (0 < queryCharacterizationLowerBound (1 / 4) (1 / 8) 3 ∧
        queryCharacterizationLowerBound (1 / 4) (1 / 8) 3 ≤ 3 / 12 ∧
        (3 : ℝ) / 12 ≤ 12 * 3 ∧
        0 < queryBoundedLowerBound (3 / 4) (1 / 8) 3) :=
  @knownDilationAndQueryCharacterization_bounds (3 / 5) 2 6 3 (1 / 2) 4 6 (1 / 4) (1 / 8) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem consumer_jordan_conditioning_small_and_large_t :
    ((0 < jordanBlockLowerConst 3 ∧
      jordanBlockPolyLower 3 (1 / 2) ≤ jordanBlockEntryEnvelope 3 (1 / 2)) ∧
      ((2 : ℝ)⁻¹ ^ 2 * (4 * 2) ≤ 3 * 3 ∧
        (3 : ℝ) * 3 ≤ 2 ^ 2 * (4 * 2)) ∧
      (dynamicalConditionLower 2 1 1 1 (1 / 2) 1 1 =
        (2 : ℝ)⁻¹ ^ 2 * 1 * 1 ∧
        dynamicalConditionUpper 2 (5 / 2) (5 / 2) 1 (1 / 2) 1 1 =
          (2 : ℝ) ^ 2 * (5 / 2) * (5 / 2))) ∧
    (0 < jordanBlockLowerConst 3 ∧
      jordanBlockPolyLower 3 4 ≤ jordanBlockEntryEnvelope 3 4) :=
  ⟨@spectralAndJordanDynamicalConditioning_bounds 3 (1 / 2) 2 4 2 3 3 1 1 (5 / 2) (5 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    jordanBlockPolyLower_le_entryEnvelope (by decide) (by norm_num)⟩

theorem consumer_scale_invariance_and_single_copy_3_4_5 :
    (normalizedLCUWeight ((1 / 10) * 3) ((1 / 10) * 7) = normalizedLCUWeight 3 7 ∧
      lcuSuccessProbability ((1 / 10) * 2) ((1 / 10) * 7) =
        lcuSuccessProbability 2 7) ∧
      (singleCopyRadius (1 / 2) * singleCopyRadiusConj (1 / 2) = 1 ∧
        (1 ≤ singleCopyRadius (1 / 2) ∧ singleCopyRadius (1 / 2) ≤ 2) ∧
        (1 / (2 : ℝ) ^ 4 ≤ singleCopyOptimalProb (1 / 2) ∧
          singleCopyOptimalProb (1 / 2) ≤ 1)) ∧
      (singleCopyRadius (3 / 4) = 2 ∧ singleCopyOptimalProb (3 / 4) = 1 / (2 : ℝ) ^ 4) :=
  @positiveScaleInvarianceAndSingleCopyOptimum_bounds (1 / 10) 3 5 4 2 (1 / 2) (3 / 4) 3 2 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Axiom Footprint Verification -/

#print axioms svdDilation_complement_and_success_bound
#print axioms dyadicWindow_expected_and_capped_queries
#print axioms twoSidedQueryCharacterization_bounds
#print axioms knownDilationAndQueryCharacterization_bounds
#print axioms jordanBlockPolyLower_le_entryEnvelope
#print axioms similarityConditionSandwich_and_product
#print axioms diagonalizableEqualRealPart_uniform_bound
#print axioms spectralAndJordanDynamicalConditioning_bounds
#print axioms positiveCommonScale_lcu_invariance
#print axioms singleCopyRadius_reciprocal_and_bounds
#print axioms singleCopyRadius_at_extremum_eq_kappa
#print axioms positiveScaleInvarianceAndSingleCopyOptimum_bounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.DynamicalConditioningComparisonRegression

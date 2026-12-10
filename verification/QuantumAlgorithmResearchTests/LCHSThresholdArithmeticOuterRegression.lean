import QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter
/-!
# Dyadic-Envelope Arithmetic and Threshold Outer Block Encodings Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSThresholdArithmeticOuterRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `dyadic_cauchy_central_and_level_envelope`. -/
def DyadicCauchyCentralAndLevelEnvelopeProp : Prop :=
  ∀ {D B0 j : ℝ} (s : ℕ),
    0 < D → D ≤ B0 → B0 < 2 * D →
    B0 * (2 : ℝ) ^ s ≤ |j| →
    (cauchyGridPointRatio D j ≤ 1 / D ∧
      1 / D < 8 * centralProposalProb B0 ∧
      (1 / 8) * cauchyGridPointRatio D j ≤ centralProposalProb B0) ∧
      (cauchyGridPointRatio D j ≤ D / (B0 ^ 2 * (4 : ℝ) ^ s) ∧
        D / (B0 ^ 2 * (4 : ℝ) ^ s) ≤ 8 * levelProposalProb B0 s ∧
        (1 / 8) * cauchyGridPointRatio D j ≤ levelProposalProb B0 s)

theorem check_dyadic_cauchy_central_and_level_envelope :
    DyadicCauchyCentralAndLevelEnvelopeProp :=
  fun {_ _ _} s hD hDB hB2D hj_level =>
    dyadic_cauchy_central_and_level_envelope s hD hDB hB2D hj_level

/-- Independent restatement of `dyadicIntervalMassSum_eq_one`. -/
def DyadicIntervalMassSumEqOneProp : Prop :=
  ∀ s_star : ℕ, dyadicIntervalMassSum s_star = 1

theorem check_dyadicIntervalMassSum_eq_one :
    DyadicIntervalMassSumEqOneProp :=
  dyadicIntervalMassSum_eq_one

/-- Independent restatement of `clampedCompAmplitude_ge_quarter`. -/
def ClampedCompAmplitudeGeQuarterProp : Prop :=
  ∀ {a_j : ℝ}, a_j ≤ 15 / 16 →
    1 / 16 ≤ 1 - a_j ∧
      1 / 4 ≤ clampedCompAmplitude a_j ∧
      0 < clampedCompAmplitude a_j

theorem check_clampedCompAmplitude_ge_quarter :
    ClampedCompAmplitudeGeQuarterProp :=
  fun ha => clampedCompAmplitude_ge_quarter ha

/-- Independent restatement of `arithmetic_outer_scaled_block_error_budget`. -/
def ArithmeticOuterScaledBlockErrorBudgetProp : Prop :=
  ∀ {eps_state tau_0 C : ℝ},
    0 < eps_state → 0 < tau_0 → 0 < C →
    arithmeticScaledBlockError
        (arithmeticOuterEta eps_state tau_0) C
        (arithmeticOuterDelta eps_state tau_0 C) =
      (2049 / 65536) * (eps_state * tau_0) ∧
      (2049 / 65536) * (eps_state * tau_0) < eps_state * tau_0 / 16 ∧
      arithmeticScaledBlockError
        (arithmeticOuterEta eps_state tau_0) C
        (arithmeticOuterDelta eps_state tau_0 C) < eps_state * tau_0 / 16

theorem check_arithmetic_outer_scaled_block_error_budget :
    ArithmeticOuterScaledBlockErrorBudgetProp :=
  fun heps htau hC => arithmetic_outer_scaled_block_error_budget heps htau hC

/-- Independent restatement of `thresholdEntryRoundingBound_eq_and_le`. -/
def ThresholdEntryRoundingBoundEqAndLeProp : Prop :=
  ∀ u : ℕ,
    thresholdEntryRoundingBound u = (5 / 4) * (1 / 2 : ℝ) ^ u ∧
      thresholdEntryRoundingBound u ≤ 2 * (1 / 2 : ℝ) ^ u

theorem check_thresholdEntryRoundingBound_eq_and_le :
    ThresholdEntryRoundingBoundEqAndLeProp :=
  thresholdEntryRoundingBound_eq_and_le

/-- Independent restatement of `threshold_outer_row_and_state_error_budget`. -/
def ThresholdOuterRowAndStateErrorBudgetProp : Prop :=
  ∀ {C eps_state tau_0 : ℝ} (u : ℕ),
    0 < eps_state → 0 < tau_0 →
    4096 * C / (eps_state * tau_0) ≤ (2 : ℝ) ^ u →
    zeta_u C u ≤ eps_state * tau_0 / 2048 ∧
      eps_state * tau_0 / 2048 ≤ arithmeticOuterEta eps_state tau_0 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta eps_state tau_0) (zeta_u C u) eps_state tau_0 ≤
        (131 / 4096) * (eps_state * tau_0) ∧
      (131 / 4096) * (eps_state * tau_0) < eps_state * tau_0 / 16 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta eps_state tau_0) (zeta_u C u) eps_state tau_0 <
        eps_state * tau_0 / 16

theorem check_threshold_outer_row_and_state_error_budget :
    ThresholdOuterRowAndStateErrorBudgetProp :=
  fun {_ _ _} u heps htau hu =>
    threshold_outer_row_and_state_error_budget u heps htau hu

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for the dyadic Cauchy proposal envelope at `D = 3, B0 = 4, j = 8, s = 1`
and probability mass sum at `s_star = 3`. -/
theorem concrete_dyadic_cauchy_envelope_and_mass :
    centralProposalProb 4 = 1 / 16 ∧
      levelProposalProb 4 1 = 1 / 128 ∧
      (1 / 8) * cauchyGridPointRatio 3 8 ≤ centralProposalProb 4 ∧
      (1 / 8) * cauchyGridPointRatio 3 8 ≤ levelProposalProb 4 1 ∧
      dyadicIntervalMassSum 3 = 1 := by
  have h_env := dyadic_cauchy_central_and_level_envelope 1
    (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) ≤ 4)
    (by norm_num : (4 : ℝ) < 2 * 3)
    (by norm_num : (4 : ℝ) * (2 : ℝ) ^ 1 ≤ |8|)
  refine ⟨?_, ?_, h_env.1.2.2, h_env.2.2.2, dyadicIntervalMassSum_eq_one 3⟩
  · unfold centralProposalProb; norm_num
  · unfold levelProposalProb; norm_num

/-- Concrete consumer for clamped complementary amplitude at `a_j = 15 / 16` and arithmetic
outer scaled block error at `eps_state = 1, tau_0 = 1, C = gaussianOuterNormalizer = 8`. -/
theorem concrete_arithmetic_outer_clamped_and_budget :
    clampedCompAmplitude (15 / 16) = 1 / 4 ∧
      arithmeticScaledBlockError
        (arithmeticOuterEta 1 1) gaussianOuterNormalizer
        (arithmeticOuterDelta 1 1 gaussianOuterNormalizer) = 2049 / 65536 ∧
      arithmeticScaledBlockError
        (arithmeticOuterEta 1 1) gaussianOuterNormalizer
        (arithmeticOuterDelta 1 1 gaussianOuterNormalizer) < 1 / 16 := by
  have h_bud := arithmetic_outer_scaled_block_error_budget
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
    (by unfold gaussianOuterNormalizer; norm_num : (0 : ℝ) < gaussianOuterNormalizer)
  refine ⟨?_, by simpa using h_bud.1, by simpa using h_bud.2.2⟩
  unfold clampedCompAmplitude
  rw [show (1 : ℝ) - 15 / 16 = (1 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Concrete consumer for the dyadic threshold outer block row error and state-compiler budget at
`u = 17, C = thresholdGaussianNormalizer = 32, eps_state = 1, tau_0 = 1`. -/
theorem concrete_threshold_outer_row_and_state_budget :
    thresholdEntryRoundingBound 17 = (5 / 4) * (1 / 2 : ℝ) ^ 17 ∧
      zeta_u thresholdGaussianNormalizer 17 = 1 / 2048 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta 1 1) (zeta_u thresholdGaussianNormalizer 17) 1 1 = 131 / 4096 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta 1 1) (zeta_u thresholdGaussianNormalizer 17) 1 1 < 1 / 16 := by
  have h_th := threshold_outer_row_and_state_error_budget 17
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
    (by unfold thresholdGaussianNormalizer; norm_num :
      4096 * thresholdGaussianNormalizer / (1 * 1) ≤ (2 : ℝ) ^ 17)
  refine ⟨(thresholdEntryRoundingBound_eq_and_le 17).1, ?_, ?_, by simpa using h_th.2.2.2.2⟩
  · unfold zeta_u thresholdGaussianNormalizer; norm_num
  · unfold thresholdScaledBlockError arithmeticOuterEta zeta_u thresholdGaussianNormalizer; norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms check_dyadic_cauchy_central_and_level_envelope
#print axioms check_dyadicIntervalMassSum_eq_one
#print axioms check_clampedCompAmplitude_ge_quarter
#print axioms check_arithmetic_outer_scaled_block_error_budget
#print axioms check_thresholdEntryRoundingBound_eq_and_le
#print axioms check_threshold_outer_row_and_state_error_budget
#print axioms concrete_dyadic_cauchy_envelope_and_mass
#print axioms concrete_arithmetic_outer_clamped_and_budget
#print axioms concrete_threshold_outer_row_and_state_budget

end QuantumAlgorithmResearchTests.LCHSThresholdArithmeticOuterRegression

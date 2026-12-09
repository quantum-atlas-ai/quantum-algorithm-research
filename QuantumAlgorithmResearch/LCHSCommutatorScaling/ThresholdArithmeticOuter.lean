import QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuterModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Dyadic-Envelope Arithmetic and Threshold Outer Block Encodings

This module proves the dyadic Cauchy proposal envelope bounds and probability mass sum identity,
the clamped complementary acceptance amplitude lower bound, the arithmetic outer block scaled
error budget, and the dyadic threshold outer block Cartesian row and state-compiler error budgets
from
`arithmetic_outer_block.tex`
and
`threshold_outer_block.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter

open scoped BigOperators

/-! ## Section 1: Dyadic Cauchy Proposal Envelope (`lem:dyadic-cauchy-proposal`) -/

/-- Dyadic Cauchy proposal envelope (`arithmetic_outer_block.tex`, Lemma `lem:dyadic-cauchy-proposal`,
lines 14–16 and 34–40):
when `0 < D`, `D ≤ B_0 < 2 D`:
1. At any central point `j`, `cauchyGridPointRatio D j ≤ 1 / D < 8 * centralProposalProb B_0`,
   hence `(1 / 8) * cauchyGridPointRatio D j ≤ centralProposalProb B_0`.
2. At any level-`s` point with `B_0 2^s ≤ |j|`,
   `cauchyGridPointRatio D j ≤ D / (B_0² 4^s) ≤ 8 * levelProposalProb B_0 s`,
   hence `(1 / 8) * cauchyGridPointRatio D j ≤ levelProposalProb B_0 s`. -/
theorem dyadic_cauchy_central_and_level_envelope
    {D B0 j : ℝ} (s : ℕ)
    (hD : 0 < D) (hDB : D ≤ B0) (hB2D : B0 < 2 * D)
    (hj_level : B0 * (2 : ℝ) ^ s ≤ |j|) :
    (cauchyGridPointRatio D j ≤ 1 / D ∧
      1 / D < 8 * centralProposalProb B0 ∧
      (1 / 8) * cauchyGridPointRatio D j ≤ centralProposalProb B0) ∧
      (cauchyGridPointRatio D j ≤ D / (B0 ^ 2 * (4 : ℝ) ^ s) ∧
        D / (B0 ^ 2 * (4 : ℝ) ^ s) ≤ 8 * levelProposalProb B0 s ∧
        (1 / 8) * cauchyGridPointRatio D j ≤ levelProposalProb B0 s) := by
  unfold cauchyGridPointRatio centralProposalProb levelProposalProb
  have hB0_pos : 0 < B0 := lt_of_lt_of_le hD hDB
  have h_denom_pos : 0 < D ^ 2 + j ^ 2 := by positivity
  have h_central1 : D / (D ^ 2 + j ^ 2) ≤ 1 / D := by
    rw [div_le_div_iff₀ h_denom_pos hD]
    nlinarith [sq_nonneg j]
  have h_central2 : 1 / D < 8 * (1 / (4 * B0)) := by
    have h_rhs : 8 * (1 / (4 * B0)) = 2 / B0 := by ring
    rw [h_rhs, div_lt_div_iff₀ hD hB0_pos]
    linarith
  have hj_sq : B0 ^ 2 * (4 : ℝ) ^ s ≤ j ^ 2 := by
    have h_lhs_nonneg : 0 ≤ B0 * (2 : ℝ) ^ s := by positivity
    have h_abs_sq : (B0 * (2 : ℝ) ^ s) ^ 2 ≤ |j| ^ 2 := by
      nlinarith
    have h_pow4 : (B0 * (2 : ℝ) ^ s) ^ 2 = B0 ^ 2 * (4 : ℝ) ^ s := by
      rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul]
      norm_num
    rw [sq_abs, h_pow4] at h_abs_sq
    exact h_abs_sq
  have h_B0_pow_pos : 0 < B0 ^ 2 * (4 : ℝ) ^ s := by positivity
  have h_level1 : D / (D ^ 2 + j ^ 2) ≤ D / (B0 ^ 2 * (4 : ℝ) ^ s) := by
    rw [div_le_div_iff₀ h_denom_pos h_B0_pow_pos]
    have h_sum_ge : B0 ^ 2 * (4 : ℝ) ^ s ≤ D ^ 2 + j ^ 2 := by
      nlinarith [sq_nonneg D]
    exact mul_le_mul_of_nonneg_left h_sum_ge (le_of_lt hD)
  have h_level2 : D / (B0 ^ 2 * (4 : ℝ) ^ s) ≤ 8 * (1 / (8 * B0 * (4 : ℝ) ^ s)) := by
    have h_rhs : 8 * (1 / (8 * B0 * (4 : ℝ) ^ s)) = 1 / (B0 * (4 : ℝ) ^ s) := by ring
    rw [h_rhs, div_le_div_iff₀ h_B0_pow_pos (by positivity : 0 < B0 * (4 : ℝ) ^ s)]
    have h_mul := mul_le_mul_of_nonneg_right hDB (by positivity : 0 ≤ B0 * (4 : ℝ) ^ s)
    linarith
  exact ⟨⟨h_central1, h_central2, by linarith⟩, ⟨h_level1, h_level2, by linarith⟩⟩

/-- The probability masses of the central interval (`1 / 2`), the `s_*` pairs of level-`s`
intervals (`2 · 2⁻ˢ⁻³` each), and the dummy outcome (`2⁻ˢ_*⁻¹`) sum to `1`
(`arithmetic_outer_block.tex`, Lemma `lem:dyadic-cauchy-proposal`, lines 25–33). -/
theorem dyadicIntervalMassSum_eq_one (s_star : ℕ) :
    dyadicIntervalMassSum s_star = 1 := by
  unfold dyadicIntervalMassSum
  induction s_star with
  | zero =>
    simp
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h_step :
        2 * (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [show k + 3 = k + 1 + 2 by omega, pow_add, pow_add (1 / 2 : ℝ) (k + 1) 1]
      ring
    linarith

/-! ## Section 2: Arithmetic Outer Block Normalizers & Error Budget (`thm:arithmetic-outer-block`) -/

/-- When the acceptance probability `a_j` is clamped to `a_j ≤ 15 / 16`, the complementary
amplitude `clampedCompAmplitude a_j = √(1 - a_j)` satisfies `1 / 4 ≤ clampedCompAmplitude a_j`,
avoiding division by tiny denominators in the arctangent angle formula
(`arithmetic_outer_block.tex`, Theorem `thm:arithmetic-outer-block`, lines 120–130). -/
theorem clampedCompAmplitude_ge_quarter
    {a_j : ℝ} (ha : a_j ≤ 15 / 16) :
    1 / 16 ≤ 1 - a_j ∧
      1 / 4 ≤ clampedCompAmplitude a_j ∧
      0 < clampedCompAmplitude a_j := by
  unfold clampedCompAmplitude
  have h_sub : 1 / 16 ≤ 1 - a_j := by linarith
  have h_quarter_sq : (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_ge : 1 / 4 ≤ Real.sqrt (1 - a_j) := by
    rw [h_quarter_sq]
    exact Real.sqrt_le_sqrt h_sub
  exact ⟨h_sub, h_ge, by linarith⟩

/-- Arithmetic outer state-compiler scaled successful-block error budget
(`arithmetic_outer_block.tex`, lines 176–185):
for `0 < eps_state`, `0 < tau_0`, `0 < C`, `η = arithmeticOuterEta eps_state tau_0`, and
`δ = arithmeticOuterDelta eps_state tau_0 C`, we have
`2 η + 4 C δ = (2049 / 65536) ε_state τ_0 < ε_state τ_0 / 16`. -/
theorem arithmetic_outer_scaled_block_error_budget
    {eps_state tau_0 C : ℝ}
    (heps : 0 < eps_state) (htau : 0 < tau_0) (hC : 0 < C) :
    arithmeticScaledBlockError
        (arithmeticOuterEta eps_state tau_0) C
        (arithmeticOuterDelta eps_state tau_0 C) =
      (2049 / 65536) * (eps_state * tau_0) ∧
      (2049 / 65536) * (eps_state * tau_0) < eps_state * tau_0 / 16 ∧
      arithmeticScaledBlockError
        (arithmeticOuterEta eps_state tau_0) C
        (arithmeticOuterDelta eps_state tau_0 C) < eps_state * tau_0 / 16 := by
  unfold arithmeticScaledBlockError arithmeticOuterEta arithmeticOuterDelta
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have h_prod_pos : 0 < eps_state * tau_0 := mul_pos heps htau
  have h_eq :
      2 * (eps_state * tau_0 / 64) + 4 * C * (eps_state * tau_0 / (262144 * C)) =
        (2049 / 65536) * (eps_state * tau_0) := by
    have h_term2 :
        4 * C * (eps_state * tau_0 / (262144 * C)) = (eps_state * tau_0 / 65536) * (C / C) := by
      ring
    rw [h_term2, div_self hC_ne]
    ring
  refine ⟨h_eq, by linarith, by linarith⟩

/-! ## Section 3: Dyadic Threshold Outer Block Row Error & State Budget (`prop:threshold-outer-block`) -/

/-- Per-entry Cartesian threshold quantization error identity and upper bound
`2⁻ᵘ + 4 · 2⁻ᵘ⁻⁴ = (5 / 4) 2⁻ᵘ ≤ 2 · 2⁻ᵘ` (`threshold_outer_block.tex`,
Proposition `prop:threshold-outer-block`, lines 70–72). -/
theorem thresholdEntryRoundingBound_eq_and_le (u : ℕ) :
    thresholdEntryRoundingBound u = (5 / 4) * (1 / 2 : ℝ) ^ u ∧
      thresholdEntryRoundingBound u ≤ 2 * (1 / 2 : ℝ) ^ u := by
  unfold thresholdEntryRoundingBound
  have h_pow : (1 / 2 : ℝ) ^ (u + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ u := by
    rw [pow_add]
    norm_num
    ring
  have h_eq : (1 / 2 : ℝ) ^ u + 4 * (1 / 2 : ℝ) ^ (u + 4) = (5 / 4) * (1 / 2 : ℝ) ^ u := by
    rw [h_pow]
    ring
  have h_nonneg : 0 ≤ (1 / 2 : ℝ) ^ u := by positivity
  exact ⟨h_eq, by linarith⟩

/-- Dyadic threshold outer block row error and state-compiler scaled block error budget
(`threshold_outer_block.tex`, lines 129–144):
when `0 < C`, `0 < eps_state`, `0 < tau_0`, and `2¹² C / (ε_state τ_0) ≤ 2^u` (`2¹² = 4096`):
1. `zeta_u C u ≤ ε_state τ_0 / 2048 ≤ arithmeticOuterEta eps_state tau_0`,
2. `thresholdScaledBlockError (arithmeticOuterEta eps_state tau_0) (zeta_u C u) eps_state tau_0 ≤ (131 / 4096) ε_state τ_0 < ε_state τ_0 / 16`. -/
theorem threshold_outer_row_and_state_error_budget
    {C eps_state tau_0 : ℝ} (u : ℕ)
    (heps : 0 < eps_state) (htau : 0 < tau_0)
    (hu : 4096 * C / (eps_state * tau_0) ≤ (2 : ℝ) ^ u) :
    zeta_u C u ≤ eps_state * tau_0 / 2048 ∧
      eps_state * tau_0 / 2048 ≤ arithmeticOuterEta eps_state tau_0 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta eps_state tau_0) (zeta_u C u) eps_state tau_0 ≤
        (131 / 4096) * (eps_state * tau_0) ∧
      (131 / 4096) * (eps_state * tau_0) < eps_state * tau_0 / 16 ∧
      thresholdScaledBlockError
        (arithmeticOuterEta eps_state tau_0) (zeta_u C u) eps_state tau_0 <
        eps_state * tau_0 / 16 := by
  unfold zeta_u arithmeticOuterEta thresholdScaledBlockError
  have h_prod_pos : 0 < eps_state * tau_0 := mul_pos heps htau
  have hu_mul : 4096 * C ≤ (2 : ℝ) ^ u * (eps_state * tau_0) :=
    (div_le_iff₀ h_prod_pos).mp hu
  have h_two_cancel : (2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = 1 := by
    rw [← mul_pow]
    norm_num
  have h_zeta : 2 * C * (1 / 2 : ℝ) ^ u ≤ eps_state * tau_0 / 2048 := by
    have h_scaled :
        (4096 * C) * (1 / 2 : ℝ) ^ u ≤ ((2 : ℝ) ^ u * (eps_state * tau_0)) * (1 / 2 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hu_mul (by positivity)
    have h_rhs :
        ((2 : ℝ) ^ u * (eps_state * tau_0)) * (1 / 2 : ℝ) ^ u = eps_state * tau_0 := by
      calc
        ((2 : ℝ) ^ u * (eps_state * tau_0)) * (1 / 2 : ℝ) ^ u
          = ((2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) * (eps_state * tau_0) := by ring
        _ = 1 * (eps_state * tau_0) := by rw [h_two_cancel]
        _ = eps_state * tau_0 := one_mul _
    linarith
  refine ⟨h_zeta, by linarith, by linarith, by linarith, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.ThresholdArithmeticOuter

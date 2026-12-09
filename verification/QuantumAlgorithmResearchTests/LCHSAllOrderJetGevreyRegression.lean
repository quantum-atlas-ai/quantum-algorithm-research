import QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey
/-!
# Regression & Consumer Tests for All-Order Gevrey-1 Jet Bounds (`AllOrderJetGevrey`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `AllOrderJetGevrey.lean`.
2. Concrete consumer instantiations for first-order Bernoulli derivative-kernel moments,
   Gevrey-1 combinatorial factorial-power inequalities, Banach-scale `μ`-weighted Gevrey-1
   majorants, and Nekhoroshev-optimal exponentially small Picard defect bounds.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSAllOrderJetGevreyRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey

/-! ## Section 1: Independent Theorem Signature Checks -/

def BernoulliDerivMomentUpperPosStatement : Prop :=
  ∀ r : ℕ, 0 < bernoulliDerivMomentUpper r

theorem bernoulliDerivMomentUpperPos_holds : BernoulliDerivMomentUpperPosStatement :=
  bernoulliDerivMomentUpper_pos

def BernoulliTailMomentUpperPosStatement : Prop :=
  ∀ (r : ℕ) (T_star : ℝ), 0 < bernoulliTailMomentUpper r T_star

theorem bernoulliTailMomentUpperPos_holds : BernoulliTailMomentUpperPosStatement :=
  bernoulliTailMomentUpper_pos

def BernoulliDerivMomentZeroStatement : Prop :=
  bernoulliDerivMoment 0 (Real.pi ^ 2 / 6) = 1 / 12

theorem bernoulliDerivMomentZero_holds : BernoulliDerivMomentZeroStatement :=
  bernoulliDerivMoment_zero

def BernoulliDerivMomentLeUpperStatement : Prop :=
  ∀ (r : ℕ) {zeta_r_plus_2 : ℝ},
    zeta_r_plus_2 ≤ Real.pi ^ 2 / 6 →
    bernoulliDerivMoment r zeta_r_plus_2 ≤ bernoulliDerivMomentUpper r

theorem bernoulliDerivMomentLeUpper_holds : BernoulliDerivMomentLeUpperStatement :=
  @bernoulliDerivMoment_le_upper

def BernoulliDerivMomentUpperSuccLeStatement : Prop :=
  ∀ r : ℕ, bernoulliDerivMomentUpper (r + 1) ≤ bernoulliDerivMomentUpper r / Real.pi

theorem bernoulliDerivMomentUpperSuccLe_holds : BernoulliDerivMomentUpperSuccLeStatement :=
  bernoulliDerivMomentUpper_succ_le

def GevreyFactorialPowerLHSLeRHSStatement : Prop :=
  ∀ {k r : ℕ}, 1 ≤ r → 2 * r + 1 ≤ k →
    gevreyFactorialPowerLHS k r ≤ gevreyFactorialPowerRHS k r

theorem gevreyFactorialPowerLHSLeRHS_holds : GevreyFactorialPowerLHSLeRHSStatement :=
  @gevreyFactorialPowerLHS_le_RHS

def GevreyFactorialPowerRealLeStatement : Prop :=
  ∀ {k r : ℕ}, 1 ≤ r → 2 * r + 1 ≤ k →
    (k : ℝ) ^ r * ((k - 2 * r).factorial : ℝ) ≤ (2 : ℝ) ^ r * ((k - 1).factorial : ℝ)

theorem gevreyFactorialPowerRealLe_holds : GevreyFactorialPowerRealLeStatement :=
  @gevrey_factorial_power_real_le

def GevreyCoreNormWeightedLeStatement : Prop :=
  ∀ {A B μ coreNormMu : ℝ} {k : ℕ},
    0 ≤ A → 1 ≤ B → 1 ≤ k →
    coreNormMu ≤ Real.exp (μ * (k : ℝ)) * gevreyUnweightedCoreBound A B k →
    coreNormMu ≤ gevreyWeightedCoreBound A B μ k

theorem gevreyCoreNormWeightedLe_holds : GevreyCoreNormWeightedLeStatement :=
  @gevrey_core_norm_weighted_le

def GevreyGlobalNormBoundLeStatement : Prop :=
  ∀ {A B μ globalNorm coreNormMu : ℝ} {k N : ℕ},
    globalNorm ≤ Real.exp (-μ) * coreNormMu * (N : ℝ) →
    coreNormMu ≤ gevreyWeightedCoreBound A B μ k →
    globalNorm ≤ gevreyGlobalNormBound μ (gevreyWeightedCoreBound A B μ k) N

theorem gevreyGlobalNormBoundLe_holds : GevreyGlobalNormBoundLeStatement :=
  @gevrey_global_norm_bound_le

def OptimalTruncationPicardCoreBoundStatement : Prop :=
  ∀ {C_1 C_2 B μ T_star c_exp ω : ℝ} {K : ℕ},
    0 ≤ C_1 → 0 ≤ C_2 → 0 ≤ B → |ω| ≤ 1 →
    2 * B * Real.exp μ * (K : ℝ) * |ω| ≤ (1 / 2 : ℝ) →
    (1 / 2 : ℝ) ^ K ≤ Real.exp (-c_exp / |ω|) →
    Real.exp (-Real.pi * T_star) ≤ Real.exp (-c_exp / |ω|) →
    orderKPicardDefectCoreBound C_1 C_2 B μ T_star ω K ≤
      optimalPicardDefectCoreBound (C_1 + C_2) c_exp ω

theorem optimalTruncationPicardCoreBound_holds : OptimalTruncationPicardCoreBoundStatement :=
  @optimal_truncation_picard_core_bound

def OptimalTruncationPicardGlobalBoundStatement : Prop :=
  ∀ {C_opt c_exp ω rNorm rCore : ℝ} (N : ℕ),
    0 ≤ C_opt →
    rNorm ≤ Real.exp (-1) * rCore * (N : ℝ) →
    rCore ≤ optimalPicardDefectCoreBound C_opt c_exp ω →
    rNorm ≤ optimalPicardDefectGlobalBound C_opt c_exp ω N

theorem optimalTruncationPicardGlobalBound_holds :
    OptimalTruncationPicardGlobalBoundStatement :=
  @optimal_truncation_picard_global_bound

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Bernoulli derivative-kernel moment and Gevrey-1 factorial-power consumer at
`r = 2, k = 7` (where `7^2 * (7 - 4)! = 49 * 6 = 294 ≤ 2^2 * 6! = 4 * 720 = 2880`). -/
theorem bernoulli_and_gevrey_combinatorial_consumer :
    bernoulliDerivMoment 0 (Real.pi ^ 2 / 6) = 1 / 12 ∧
    0 < bernoulliDerivMomentUpper 2 ∧
    bernoulliDerivMoment 2 (Real.pi ^ 2 / 6) ≤ bernoulliDerivMomentUpper 2 ∧
    bernoulliDerivMomentUpper 3 ≤ bernoulliDerivMomentUpper 2 / Real.pi ∧
    gevreyFactorialPowerLHS 7 2 = 294 ∧
    gevreyFactorialPowerRHS 7 2 = 2880 ∧
    (7 : ℝ) ^ 2 * ((7 - 2 * 2).factorial : ℝ) ≤ (2 : ℝ) ^ 2 * ((7 - 1).factorial : ℝ) := by
  refine ⟨bernoulliDerivMoment_zero,
    bernoulliDerivMomentUpper_pos 2,
    bernoulliDerivMoment_le_upper 2 (le_refl _),
    bernoulliDerivMomentUpper_succ_le 2,
    by decide,
    by decide,
    gevrey_factorial_power_real_le (k := 7) (r := 2) (by decide) (by decide)⟩

/-- Gevrey-1 weighted core-norm and Nekhoroshev optimal truncation consumer at
`A = 2, B = 3, μ = 1, k = 4, C_1 = 2, C_2 = 3, K = 5, N = 50`. -/
theorem gevrey_and_optimal_truncation_consumer
    {coreNormMu globalNorm T_star c_exp ω rNorm rCore : ℝ}
    (h_trans : coreNormMu ≤ Real.exp (1 * (4 : ℝ)) * gevreyUnweightedCoreBound 2 3 4)
    (h_glob : globalNorm ≤ Real.exp (-1) * coreNormMu * (50 : ℝ))
    (hω1 : |ω| ≤ 1)
    (h_step : 2 * 3 * Real.exp 1 * (5 : ℝ) * |ω| ≤ (1 / 2 : ℝ))
    (h_pow : (1 / 2 : ℝ) ^ 5 ≤ Real.exp (-c_exp / |ω|))
    (h_tail : Real.exp (-Real.pi * T_star) ≤ Real.exp (-c_exp / |ω|))
    (hrNorm : rNorm ≤ Real.exp (-1) * rCore * (50 : ℝ))
    (hrCore : rCore ≤ orderKPicardDefectCoreBound 2 3 3 1 T_star ω 5) :
    coreNormMu ≤ gevreyWeightedCoreBound 2 3 1 4 ∧
    globalNorm ≤ gevreyGlobalNormBound 1 (gevreyWeightedCoreBound 2 3 1 4) 50 ∧
    orderKPicardDefectCoreBound 2 3 3 1 T_star ω 5 ≤
      optimalPicardDefectCoreBound 5 c_exp ω ∧
    rNorm ≤ optimalPicardDefectGlobalBound 5 c_exp ω 50 := by
  have h_w := gevrey_core_norm_weighted_le (A := 2) (B := 3) (μ := 1) (k := 4)
    (by norm_num) (by norm_num) (by decide) h_trans
  have h_g := gevrey_global_norm_bound_le h_glob h_w
  have h_opt_core :
      orderKPicardDefectCoreBound 2 3 3 1 T_star ω 5 ≤
        optimalPicardDefectCoreBound 5 c_exp ω := by
    have h := optimal_truncation_picard_core_bound
      (C_1 := 2) (C_2 := 3) (B := 3) (μ := 1) (T_star := T_star) (c_exp := c_exp) (ω := ω) (K := 5)
      (by norm_num) (by norm_num) (by norm_num) hω1 h_step h_pow h_tail
    have h5 : (2 : ℝ) + 3 = 5 := by norm_num
    rwa [h5] at h
  have h_opt_glob := optimal_truncation_picard_global_bound 50
    (C_opt := 5) (c_exp := c_exp) (ω := ω)
    (by norm_num) hrNorm (hrCore.trans h_opt_core)
  exact ⟨h_w, h_g, h_opt_core, h_opt_glob⟩

/-! ## Section 3: Axiom Audit -/

#print axioms bernoulliDerivMomentUpper_pos
#print axioms bernoulliTailMomentUpper_pos
#print axioms bernoulliDerivMoment_zero
#print axioms bernoulliDerivMoment_le_upper
#print axioms bernoulliDerivMomentUpper_succ_le
#print axioms pow_mul_sub_one_sub_factorial_le
#print axioms gevreyFactorialPowerLHS_le_RHS
#print axioms gevrey_factorial_power_real_le
#print axioms gevrey_core_norm_weighted_le
#print axioms gevrey_global_norm_bound_le
#print axioms orderKPicardDefectCoreBound_nonneg
#print axioms optimal_truncation_picard_core_bound
#print axioms optimal_truncation_picard_global_bound
#print axioms bernoulli_and_gevrey_combinatorial_consumer
#print axioms gevrey_and_optimal_truncation_consumer

end QuantumAlgorithmResearchTests.LCHSAllOrderJetGevreyRegression

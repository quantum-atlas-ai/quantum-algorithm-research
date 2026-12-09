import QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect
/-!
# Regression & Consumer Tests for Normal-Form Picard Defect (`NormalFormPicardDefect`)

Verifies:
1. Independent `Prop` restatements of all main theorems in `NormalFormPicardDefect.lean`.
2. Concrete consumer instantiations for full-line Picard residual jet cancellation,
   Cauchy Taylor remainder bounds, and finite-horizon Picard defect core-norm and
   extensive `O(N)` global operator-norm bounds.
3. Axiom audit (`#print axioms`) confirming only `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearchTests.LCHSNormalFormPicardDefectRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect

/-! ## Section 1: Independent Theorem Signature Checks -/

def FullLinePicardResidual2EqStatement : Prop :=
  ∀ ω Q2 Q3 rem3 : ℝ,
    fullLinePicardResidual2 ω Q2 Q3 rem3 = -3 * ω ^ 2 * Q3 - rem3

theorem fullLinePicardResidual2Eq_holds : FullLinePicardResidual2EqStatement :=
  fullLinePicardResidual2_eq

def FullLinePicardResidual3EqStatement : Prop :=
  ∀ ω Q2 Q3 rem3 : ℝ,
    fullLinePicardResidual3 ω Q2 Q3 rem3 = -rem3

theorem fullLinePicardResidual3Eq_holds : FullLinePicardResidual3EqStatement :=
  fullLinePicardResidual3_eq

def AbsFullLinePicardResidual2LeStatement : Prop :=
  ∀ ω Q2 Q3 rem3 : ℝ,
    |fullLinePicardResidual2 ω Q2 Q3 rem3| ≤ 3 * ω ^ 2 * |Q3| + |rem3|

theorem absFullLinePicardResidual2Le_holds : AbsFullLinePicardResidual2LeStatement :=
  abs_fullLinePicardResidual2_le

def AbsFullLinePicardResidual3EqStatement : Prop :=
  ∀ ω Q2 Q3 rem3 : ℝ,
    |fullLinePicardResidual3 ω Q2 Q3 rem3| = |rem3|

theorem absFullLinePicardResidual3Eq_holds : AbsFullLinePicardResidual3EqStatement :=
  abs_fullLinePicardResidual3_eq

def CauchyTailPartialSumLeBoundStatement : Prop :=
  ∀ {M_star ω_star u : ℝ} (m K : ℕ),
    0 ≤ M_star → 0 < ω_star → 0 ≤ u → u < ω_star →
    cauchyTailPartialSum M_star ω_star u m K ≤ cauchyTailBound M_star ω_star u m

theorem cauchyTailPartialSumLeBound_holds : CauchyTailPartialSumLeBoundStatement :=
  @cauchyTailPartialSum_le_bound

def CauchyTailBoundLeTwoMulStatement : Prop :=
  ∀ {M_star ω_star u : ℝ} (m : ℕ),
    0 ≤ M_star → 0 < ω_star → 0 ≤ u → u ≤ ω_star / 2 →
    cauchyTailBound M_star ω_star u m ≤ (2 * M_star / ω_star ^ m) * u ^ m

theorem cauchyTailBoundLeTwoMul_holds : CauchyTailBoundLeTwoMulStatement :=
  @cauchyTailBound_le_two_mul

def PicardDefectCoreBoundNonnegStatement : Prop :=
  ∀ (m : ℕ) {C_m C_tail T_star ω : ℝ},
    0 ≤ C_m → 0 ≤ C_tail →
    0 ≤ picardDefectCoreBound m C_m C_tail T_star ω

theorem picardDefectCoreBoundNonneg_holds : PicardDefectCoreBoundNonnegStatement :=
  @picardDefectCoreBound_nonneg

def PicardDefectGlobalBoundNonnegStatement : Prop :=
  ∀ (m : ℕ) {C_m C_tail T_star ω : ℝ} (N : ℕ),
    0 ≤ C_m → 0 ≤ C_tail →
    0 ≤ picardDefectGlobalBound m C_m C_tail T_star ω N

theorem picardDefectGlobalBoundNonneg_holds : PicardDefectGlobalBoundNonnegStatement :=
  @picardDefectGlobalBound_nonneg

def PicardDefectCoreBoundZeroStatement : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ C_m C_tail T_star : ℝ,
    picardDefectCoreBound m C_m C_tail T_star 0 = 0

theorem picardDefectCoreBoundZero_holds : PicardDefectCoreBoundZeroStatement :=
  @picardDefectCoreBound_zero

def PicardDefectCoreBoundLeCombinedPowStatement : Prop :=
  ∀ {m : ℕ} {C_m C_tail T_star ω : ℝ},
    1 ≤ m → 0 ≤ C_m → 0 ≤ C_tail →
    Real.exp (-2 * Real.pi * T_star) ≤ |ω| ^ (m - 1) →
    picardDefectCoreBound m C_m C_tail T_star ω ≤ (C_m + C_tail) * |ω| ^ m

theorem picardDefectCoreBoundLeCombinedPow_holds :
    PicardDefectCoreBoundLeCombinedPowStatement :=
  @picardDefectCoreBound_le_combined_pow

def PicardDefectExtensiveGlobalBoundStatement : Prop :=
  ∀ (m : ℕ) {C_m C_tail T_star ω μ'' rNorm rCoreNorm : ℝ} (N : ℕ),
    1 ≤ μ'' → 0 ≤ rCoreNorm →
    rNorm ≤ Real.exp (-μ'') * rCoreNorm * (N : ℝ) →
    rCoreNorm ≤ picardDefectCoreBound m C_m C_tail T_star ω →
    rNorm ≤ picardDefectGlobalBound m C_m C_tail T_star ω N

theorem picardDefectExtensiveGlobalBound_holds :
    PicardDefectExtensiveGlobalBoundStatement :=
  @picardDefect_extensive_global_bound

/-! ## Section 2: Concrete Consumer Instantiations -/

/-- Full-line Picard residual jet cancellation and Cauchy Taylor remainder consumer at
`ω = 1 / 4, Q2 = 3, Q3 = 2, rem3 = 1 / 16` and `M_* = 4, ω_* = 1, u = 1 / 4, m = 3, K = 2`. -/
theorem full_line_picard_and_cauchy_consumer :
    fullLinePicardResidual2 (1 / 4) 3 2 (1 / 16) = -7 / 16 ∧
    fullLinePicardResidual3 (1 / 4) 3 2 (1 / 16) = -1 / 16 ∧
    |fullLinePicardResidual2 (1 / 4) 3 2 (1 / 16)| ≤ 3 * (1 / 4 : ℝ) ^ 2 * |2| + |1 / 16| ∧
    |fullLinePicardResidual3 (1 / 4) 3 2 (1 / 16)| = |1 / 16| ∧
    cauchyTailPartialSum 4 1 (1 / 4) 3 2 ≤ (2 * (4 : ℝ) / (1 : ℝ) ^ 3) * (1 / 4 : ℝ) ^ 3 := by
  have h2_eq : fullLinePicardResidual2 (1 / 4) 3 2 (1 / 16) = -7 / 16 := by
    rw [fullLinePicardResidual2_eq]
    norm_num
  have h3_eq : fullLinePicardResidual3 (1 / 4) 3 2 (1 / 16) = -1 / 16 := by
    rw [fullLinePicardResidual3_eq]
    norm_num
  have h2_abs := abs_fullLinePicardResidual2_le (1 / 4) 3 2 (1 / 16)
  have h3_abs := abs_fullLinePicardResidual3_eq (1 / 4) 3 2 (1 / 16)
  have hc_sum := cauchyTailPartialSum_le_bound (M_star := 4) (ω_star := 1) (u := 1 / 4) 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_two := cauchyTailBound_le_two_mul (M_star := 4) (ω_star := 1) (u := 1 / 4) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h2_eq, h3_eq, h2_abs, h3_abs, hc_sum.trans hc_two⟩

/-- Finite-horizon Picard defect consumer for `m = 3, C_3 = 2, C_tail = 1, N = 100`:
verifies vanishing at `ω = 0`, logarithmic horizon matching `(2 + 1) * |ω|^3 = 3 * |ω|^3`,
and the extensive global operator-norm bound at `μ'' = 3 / 2 ≥ 1`. -/
theorem finite_horizon_picard_defect_consumer {T_star ω rNorm rCoreNorm : ℝ}
    (h_tail : Real.exp (-2 * Real.pi * T_star) ≤ |ω| ^ 2)
    (hrCore0 : 0 ≤ rCoreNorm)
    (hrNorm : rNorm ≤ Real.exp (-(3 / 2 : ℝ)) * rCoreNorm * (100 : ℝ))
    (hrCore : rCoreNorm ≤ picardDefectCoreBound 3 2 1 T_star ω) :
    picardDefectCoreBound 3 2 1 T_star 0 = 0 ∧
    0 ≤ picardDefectGlobalBound 3 2 1 T_star ω 100 ∧
    picardDefectCoreBound 3 2 1 T_star ω ≤ 3 * |ω| ^ 3 ∧
    rNorm ≤ picardDefectGlobalBound 3 2 1 T_star ω 100 := by
  have h_zero := picardDefectCoreBound_zero (m := 3) (by decide) 2 1 T_star
  have h_nonneg := picardDefectGlobalBound_nonneg 3
    (C_m := 2) (C_tail := 1) (T_star := T_star) (ω := ω) 100
    (by norm_num) (by norm_num)
  have h_comb := picardDefectCoreBound_le_combined_pow (m := 3) (C_m := 2) (C_tail := 1)
    (T_star := T_star) (ω := ω) (by decide) (by norm_num) (by norm_num) h_tail
  have h_ext := picardDefect_extensive_global_bound 3 100 (μ'' := 3 / 2)
    (by norm_num) hrCore0 hrNorm hrCore
  refine ⟨h_zero, h_nonneg, ?_, h_ext⟩
  linarith

/-! ## Section 3: Axiom Audit -/

#print axioms fullLinePicardResidual2_eq
#print axioms fullLinePicardResidual3_eq
#print axioms abs_fullLinePicardResidual2_le
#print axioms abs_fullLinePicardResidual3_eq
#print axioms one_sub_mul_geom_sum
#print axioms geom_sum_le_inv_one_sub
#print axioms cauchyTailPartialSum_le_bound
#print axioms cauchyTailBound_le_two_mul
#print axioms picardDefectCoreBound_nonneg
#print axioms picardDefectGlobalBound_nonneg
#print axioms picardDefectCoreBound_zero
#print axioms picardDefectCoreBound_le_combined_pow
#print axioms picardDefect_extensive_global_bound
#print axioms full_line_picard_and_cauchy_consumer
#print axioms finite_horizon_picard_defect_consumer

end QuantumAlgorithmResearchTests.LCHSNormalFormPicardDefectRegression

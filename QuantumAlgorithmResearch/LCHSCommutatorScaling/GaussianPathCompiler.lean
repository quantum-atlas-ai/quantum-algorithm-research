import QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompilerModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Open-Path Gaussian Dark-Space and Operator Compilers

This module proves the analytic perturbation bounds, banded Givens/Cholesky contraction
properties, scaled bulk-gap positivity, and vacuum-loss dilation identities from
Theorem `thm:small-time-dark-path-compiler`, Lemma `lem:banded-gaussian-word`, and
Theorem `thm:small-time-arbitrary-path-compiler` of
`gaussian_dark_compiler.tex`
and
`gaussian_operator_compiler.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler

/-! ## Section 1: Small-Time Dark-Space Polar Frame & Logical Ratio (`gaussian_dark_compiler.tex`) -/

/-- On the analytic disk `|t| ≤ ρ_dark = 2⁻¹² = 1 / 4096` and small-time window
`0 ≤ T ≤ T_* = 2⁻¹⁶ = 1 / 65536`:
1. The polar sum defect satisfies `darkPolarSumDefect t = 256 |t| ≤ 1 / 16` (`< 1`, ensuring
   analyticity of `S(t)⁻¹/²`),
2. The orthogonal frame defect satisfies `darkOrthogonalDefect t = 1792 |t| ≤ 7 / 16`,
3. The Cauchy truncation ratio on `|t| ≤ T` satisfies `16 * T ≤ darkAnalyticRadius`
   (`T / ρ_dark ≤ 1 / 16`, `gaussian_dark_compiler.tex`, lines 116–122). -/
theorem dark_polar_and_truncation_ratio_bounds
    {t T : ℝ} (ht : |t| ≤ darkAnalyticRadius)
    (hT0 : 0 ≤ T) (hT : T ≤ smallTimeWindowTStar) :
    darkPolarSumDefect t ≤ 1 / 16 ∧
      darkOrthogonalDefect t ≤ 7 / 16 ∧
      0 ≤ 16 * T ∧
      16 * T ≤ darkAnalyticRadius := by
  unfold darkPolarSumDefect darkOrthogonalDefect darkAnalyticRadius smallTimeWindowTStar at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On the small-time window `0 ≤ T ≤ T_* = 2⁻¹⁶ = 1 / 65536`, the core logical ratio
perturbation `darkLogicalRatioCoreDefect T = 1792 T (1 + 5 T) + 5 T` satisfies:
- `0 ≤ darkLogicalRatioCoreDefect T`,
- `darkLogicalRatioCoreDefect T < 1 / 4`,
- `Real.sqrt 2 * darkLogicalRatioCoreDefect T < 1 / 2`
(`gaussian_dark_compiler.tex`, Eq. `eq:dark-logical-ratio`, lines 118–119). -/
theorem dark_logical_ratio_perturbation_bound
    {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ smallTimeWindowTStar) :
    0 ≤ darkLogicalRatioCoreDefect T ∧
      darkLogicalRatioCoreDefect T < 1 / 4 ∧
      Real.sqrt 2 * darkLogicalRatioCoreDefect T < 1 / 2 := by
  have hT_def : smallTimeWindowTStar = 1 / 65536 := rfl
  rw [hT_def] at hT
  have h_core_nonneg : 0 ≤ darkLogicalRatioCoreDefect T := by
    unfold darkLogicalRatioCoreDefect
    positivity
  have h_quad : T * T ≤ (1 / 65536) * T := by
    nlinarith [mul_nonneg hT0 (sub_nonneg.mpr hT)]
  have h_core_lt : darkLogicalRatioCoreDefect T < 1 / 4 := by
    unfold darkLogicalRatioCoreDefect
    linarith
  have h_sqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h_prod_le :
      Real.sqrt 2 * darkLogicalRatioCoreDefect T ≤ (3 / 2) * darkLogicalRatioCoreDefect T :=
    mul_le_mul_of_nonneg_right h_sqrt2 h_core_nonneg
  refine ⟨h_core_nonneg, h_core_lt, ?_⟩
  linarith

/-- Whenever the logical amplitude ratio `r` satisfies `|r - 1| ≤ 1 / 2`, we have
`1 / 2 ≤ r ≤ 3 / 2`, and the post-selected logical filter amplitude and probability satisfy
`1 / 4 ≤ min (1 : ℝ) r / 2` and `1 / 16 ≤ (min (1 : ℝ) r / 2) ^ 2`
(`gaussian_dark_compiler.tex`, lines 119 and 140–143). -/
theorem dark_logical_filter_success_lower_bound
    {r : ℝ} (hr : |r - 1| ≤ 1 / 2) :
    (1 / 2 ≤ r ∧ r ≤ 3 / 2) ∧
      1 / 4 ≤ min (1 : ℝ) r / 2 ∧
      1 / 16 ≤ (min (1 : ℝ) r / 2) ^ 2 := by
  have h_abs := abs_le.mp hr
  have hr_lo : 1 / 2 ≤ r := by linarith
  have hr_hi : r ≤ 3 / 2 := by linarith
  have h_min : 1 / 2 ≤ min (1 : ℝ) r := le_min (by norm_num) hr_lo
  have h_amp : 1 / 4 ≤ min (1 : ℝ) r / 2 := by linarith
  have h_sq : 1 / 16 ≤ (min (1 : ℝ) r / 2) ^ 2 := by
    nlinarith
  exact ⟨⟨hr_lo, hr_hi⟩, h_amp, h_sq⟩

/-! ## Section 2: Banded QR / Cholesky Perturbation & Givens Rotation Count -/

/-- For positive system size `N > 0` and half-bandwidth `w > 0`, the banded Givens rotation
count `bandedGivensCount N w = 2 N w` is strictly positive (`gaussian_dark_compiler.tex`,
Lemma `lem:banded-gaussian-word`, line 152). -/
theorem bandedGivensCount_pos {N w : ℕ} (hN : 0 < N) (hw : 0 < w) :
    0 < bandedGivensCount N w := by
  unfold bandedGivensCount
  positivity

/-- Contraction invariance and Lipschitz bound for the Cholesky fixed-point map majorant
`choleskyContractionStep f x = f + x²` (`gaussian_dark_compiler.tex`, lines 172–175):
for `0 ≤ f ≤ 1 / 8` and `0 ≤ x ≤ 2 * f`:
1. `choleskyContractionStep f x ≤ f + 4 * f ^ 2 ≤ (3 / 2) * f ≤ 2 * f` (ball invariance),
2. For any `x, y` with `|x| ≤ 2 * f` and `|y| ≤ 2 * f`,
   `|choleskyContractionStep f x - choleskyContractionStep f y| ≤ (1 / 2) * |x - y|`
   (contraction with factor `1 / 2`). -/
theorem cholesky_contraction_invariance
    {f x y : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 8)
    (hx0 : 0 ≤ x) (hx : x ≤ 2 * f)
    (hx_abs : |x| ≤ 2 * f) (hy_abs : |y| ≤ 2 * f) :
    (choleskyContractionStep f x ≤ f + 4 * f ^ 2 ∧
      f + 4 * f ^ 2 ≤ (3 / 2) * f ∧
      (3 / 2) * f ≤ 2 * f) ∧
      |choleskyContractionStep f x - choleskyContractionStep f y| ≤ (1 / 2) * |x - y| := by
  unfold choleskyContractionStep
  have hx_sq : x ^ 2 ≤ (2 * f) ^ 2 := by
    nlinarith
  have hf_sq : f ^ 2 ≤ (1 / 8) * f := by
    nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hf)]
  have h_step1 : f + x ^ 2 ≤ f + 4 * f ^ 2 := by linarith
  have h_step2 : f + 4 * f ^ 2 ≤ (3 / 2) * f := by linarith
  have h_step3 : (3 / 2) * f ≤ 2 * f := by linarith
  have h_diff_eq : (f + x ^ 2) - (f + y ^ 2) = (x + y) * (x - y) := by ring
  have h_sum_abs : |x + y| ≤ 1 / 2 := by
    calc
      |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ 2 * f + 2 * f := add_le_add hx_abs hy_abs
      _ ≤ 1 / 2 := by linarith
  have h_lip : |(f + x ^ 2) - (f + y ^ 2)| ≤ (1 / 2) * |x - y| := by
    rw [h_diff_eq, abs_mul]
    exact mul_le_mul_of_nonneg_right h_sum_abs (abs_nonneg (x - y))
  exact ⟨⟨h_step1, h_step2, h_step3⟩, h_lip⟩

/-! ## Section 3: Arbitrary-Input Gaussian Operator Block & Vacuum-Loss Dilation -/

/-- On the operator-compiler analytic disk `|t| ≤ ρ_op = 2⁻¹⁴ = 1 / 16384`:
1. `operatorPolarSumDefect t = 320 |t| ≤ 5 / 256 < 1 / 16`,
2. `bulkScaledGapDefect t = 75 |t| (1 + 2240 |t|)² + 8 (2240 |t|)² < 1 / 4`,
3. `15 / 4 < 4 - bulkScaledGapDefect t` (showing the scaled bulk generator `J(t)/t` stays
   inside the disk of radius `1/4` around `4I` and has strictly positive real part `> 15/4`,
   `gaussian_operator_compiler.tex`, lines 71 and 172–177). -/
theorem bulk_scaled_gap_defect_lt_quarter
    {t : ℝ} (ht : |t| ≤ operatorAnalyticRadius) :
    operatorPolarSumDefect t ≤ 5 / 256 ∧
      bulkScaledGapDefect t < 1 / 4 ∧
      15 / 4 < 4 - bulkScaledGapDefect t := by
  have h_op_def : operatorAnalyticRadius = 1 / 16384 := rfl
  rw [h_op_def] at ht
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h_polar : operatorPolarSumDefect t ≤ 5 / 256 := by
    unfold operatorPolarSumDefect
    linarith
  have h_factor_nonneg : 0 ≤ 1 + 2240 * |t| := by positivity
  have h_factor_le : 1 + 2240 * |t| ≤ 1 + 2240 * (1 / 16384) := by linarith
  have h_factor_sq : (1 + 2240 * |t|) ^ 2 ≤ (1 + 2240 * (1 / 16384)) ^ 2 := by
    nlinarith
  have h_term1 :
      75 * |t| * (1 + 2240 * |t|) ^ 2 ≤
        75 * (1 / 16384) * (1 + 2240 * (1 / 16384)) ^ 2 := by
    have h1 : 75 * |t| * (1 + 2240 * |t|) ^ 2 ≤ 75 * |t| * (1 + 2240 * (1 / 16384)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_factor_sq (by positivity)
    have h2 :
        75 * |t| * (1 + 2240 * (1 / 16384)) ^ 2 ≤
          75 * (1 / 16384) * (1 + 2240 * (1 / 16384)) ^ 2 := by
      linarith
    exact le_trans h1 h2
  have h_term2 : 8 * (2240 * |t|) ^ 2 ≤ 8 * (2240 * (1 / 16384)) ^ 2 := by
    nlinarith
  have h_bulk : bulkScaledGapDefect t < 1 / 4 := by
    unfold bulkScaledGapDefect
    linarith
  refine ⟨h_polar, h_bulk, by linarith⟩

/-- For any singular value `c ∈ [0, 1]`, the complementary loss amplitude
`d_c = vacuumLossDilationComp c = √(1 - c²)` satisfies `d_c ∈ [0, 1]`, `c² + d_c² = 1`, and the
2×2 mode rotation `[[c, d_c], [-d_c, c]]` is orthogonal with determinant `1`
(`gaussian_operator_compiler.tex`, Eq. `eq:fermionic-loss-dilation`, line 103). -/
theorem vacuum_loss_dilation_unitary_identities
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ vacuumLossDilationComp c ∧
      vacuumLossDilationComp c ≤ 1 ∧
      c ^ 2 + (vacuumLossDilationComp c) ^ 2 = 1 ∧
      c * (-vacuumLossDilationComp c) + vacuumLossDilationComp c * c = 0 ∧
      c * c - (-vacuumLossDilationComp c) * vacuumLossDilationComp c = 1 := by
  unfold vacuumLossDilationComp
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith
  have h_one_sub : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr hc_sq
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
  have h_sqrt_le_one : Real.sqrt (1 - c ^ 2) ≤ 1 := by
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have h_sq_eq : (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h_one_sub
  have h_det :
      c * c - (-Real.sqrt (1 - c ^ 2)) * Real.sqrt (1 - c ^ 2) =
        c ^ 2 + (Real.sqrt (1 - c ^ 2)) ^ 2 := by
    ring
  refine ⟨h_sqrt_nonneg, h_sqrt_le_one, by linarith, by ring, by linarith⟩

/-- Rescaled path operator block bounds (`gaussian_operator_compiler.tex`, lines 147–161):
1. When `exp_xi_quarter ≤ 3 / 2` (bounding `e^{1/4} ≈ 1.284 ≤ 3/2`), the rescaled active block
   norm satisfies `exp_xi_quarter / 32 ≤ 3 / 64 < 1 / 16` (strictly inside the normal-form
   compiler convergence radius `ρ_op = 1 / 16`),
2. For `0 < γ ≤ 1`, `0 ≤ τ_0 ≤ normKT`, and compilation error `η ≤ τ_0 / 64`, the rescaled
   path block output norm `rescaledPathBlockNorm normKT γ = normKT / (32 * γ)` satisfies
   `τ_0 / 32 ≤ rescaledPathBlockNorm normKT γ` and
   `τ_0 / 64 ≤ rescaledPathBlockNorm normKT γ - η`. -/
theorem rescaled_path_operator_block_bounds
    {exp_xi_quarter normKT γ τ_0 η : ℝ}
    (h_exp : exp_xi_quarter ≤ 3 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hτ0 : 0 ≤ τ_0) (h_norm : τ_0 ≤ normKT)
    (hη : η ≤ τ_0 / 64) :
    (exp_xi_quarter / 32 ≤ 3 / 64 ∧ (3 : ℝ) / 64 < 1 / 16) ∧
      τ_0 / 32 ≤ rescaledPathBlockNorm normKT γ ∧
      τ_0 / 64 ≤ rescaledPathBlockNorm normKT γ - η := by
  unfold rescaledPathBlockNorm
  have h_div_γ : τ_0 ≤ normKT / γ := by
    rw [le_div_iff₀ hγ0]
    calc
      τ_0 * γ ≤ τ_0 * 1 := mul_le_mul_of_nonneg_left hγ1 hτ0
      _ = τ_0 := mul_one τ_0
      _ ≤ normKT := h_norm
  have h_block_lo : τ_0 / 32 ≤ normKT / (32 * γ) := by
    have h_eq : normKT / (32 * γ) = (normKT / γ) / 32 := by ring
    rw [h_eq]
    linarith
  refine ⟨⟨by linarith, by norm_num⟩, h_block_lo, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler

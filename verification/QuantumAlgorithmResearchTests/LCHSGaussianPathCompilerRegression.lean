import QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Open-Path Gaussian Dark-Space and Operator Compilers Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers at
`T = 2⁻¹⁶ = 1 / 65536` and `|t| = 2⁻¹⁴ = 1 / 16384`, and `#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSGaussianPathCompilerRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.GaussianPathCompiler

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `dark_polar_and_truncation_ratio_bounds`. -/
def DarkPolarAndTruncationRatioBoundsProp : Prop :=
  ∀ {t T : ℝ}, |t| ≤ darkAnalyticRadius →
    0 ≤ T → T ≤ smallTimeWindowTStar →
    darkPolarSumDefect t ≤ 1 / 16 ∧
      darkOrthogonalDefect t ≤ 7 / 16 ∧
      0 ≤ 16 * T ∧
      16 * T ≤ darkAnalyticRadius

theorem check_dark_polar_and_truncation_ratio_bounds :
    DarkPolarAndTruncationRatioBoundsProp :=
  fun ht hT0 hT => dark_polar_and_truncation_ratio_bounds ht hT0 hT

/-- Independent restatement of `dark_logical_ratio_perturbation_bound`. -/
def DarkLogicalRatioPerturbationBoundProp : Prop :=
  ∀ {T : ℝ}, 0 ≤ T → T ≤ smallTimeWindowTStar →
    0 ≤ darkLogicalRatioCoreDefect T ∧
      darkLogicalRatioCoreDefect T < 1 / 4 ∧
      Real.sqrt 2 * darkLogicalRatioCoreDefect T < 1 / 2

theorem check_dark_logical_ratio_perturbation_bound :
    DarkLogicalRatioPerturbationBoundProp :=
  fun hT0 hT => dark_logical_ratio_perturbation_bound hT0 hT

/-- Independent restatement of `dark_logical_filter_success_lower_bound`. -/
def DarkLogicalFilterSuccessLowerBoundProp : Prop :=
  ∀ {r : ℝ}, |r - 1| ≤ 1 / 2 →
    (1 / 2 ≤ r ∧ r ≤ 3 / 2) ∧
      1 / 4 ≤ min (1 : ℝ) r / 2 ∧
      1 / 16 ≤ (min (1 : ℝ) r / 2) ^ 2

theorem check_dark_logical_filter_success_lower_bound :
    DarkLogicalFilterSuccessLowerBoundProp :=
  fun hr => dark_logical_filter_success_lower_bound hr

/-- Independent restatement of `bandedGivensCount_pos`. -/
def BandedGivensCountPosProp : Prop :=
  ∀ {N w : ℕ}, 0 < N → 0 < w → 0 < bandedGivensCount N w

theorem check_bandedGivensCount_pos : BandedGivensCountPosProp :=
  fun hN hw => bandedGivensCount_pos hN hw

/-- Independent restatement of `cholesky_contraction_invariance`. -/
def CholeskyContractionInvarianceProp : Prop :=
  ∀ {f x y : ℝ}, 0 ≤ f → f ≤ 1 / 8 → 0 ≤ x → x ≤ 2 * f →
    |x| ≤ 2 * f → |y| ≤ 2 * f →
    (choleskyContractionStep f x ≤ f + 4 * f ^ 2 ∧
      f + 4 * f ^ 2 ≤ (3 / 2) * f ∧
      (3 / 2) * f ≤ 2 * f) ∧
      |choleskyContractionStep f x - choleskyContractionStep f y| ≤ (1 / 2) * |x - y|

theorem check_cholesky_contraction_invariance :
    CholeskyContractionInvarianceProp :=
  fun hf0 hf hx0 hx hx_abs hy_abs =>
    cholesky_contraction_invariance hf0 hf hx0 hx hx_abs hy_abs

/-- Independent restatement of `bulk_scaled_gap_defect_lt_quarter`. -/
def BulkScaledGapDefectLtQuarterProp : Prop :=
  ∀ {t : ℝ}, |t| ≤ operatorAnalyticRadius →
    operatorPolarSumDefect t ≤ 5 / 256 ∧
      bulkScaledGapDefect t < 1 / 4 ∧
      15 / 4 < 4 - bulkScaledGapDefect t

theorem check_bulk_scaled_gap_defect_lt_quarter :
    BulkScaledGapDefectLtQuarterProp :=
  fun ht => bulk_scaled_gap_defect_lt_quarter ht

/-- Independent restatement of `vacuum_loss_dilation_unitary_identities`. -/
def VacuumLossDilationUnitaryIdentitiesProp : Prop :=
  ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
    0 ≤ vacuumLossDilationComp c ∧
      vacuumLossDilationComp c ≤ 1 ∧
      c ^ 2 + (vacuumLossDilationComp c) ^ 2 = 1 ∧
      c * (-vacuumLossDilationComp c) + vacuumLossDilationComp c * c = 0 ∧
      c * c - (-vacuumLossDilationComp c) * vacuumLossDilationComp c = 1

theorem check_vacuum_loss_dilation_unitary_identities :
    VacuumLossDilationUnitaryIdentitiesProp :=
  fun hc0 hc1 => vacuum_loss_dilation_unitary_identities hc0 hc1

/-- Independent restatement of `rescaled_path_operator_block_bounds`. -/
def RescaledPathOperatorBlockBoundsProp : Prop :=
  ∀ {exp_xi_quarter normKT γ τ_0 η : ℝ},
    exp_xi_quarter ≤ 3 / 2 →
    0 < γ → γ ≤ 1 →
    0 ≤ τ_0 → τ_0 ≤ normKT →
    η ≤ τ_0 / 64 →
    (exp_xi_quarter / 32 ≤ 3 / 64 ∧ (3 : ℝ) / 64 < 1 / 16) ∧
      τ_0 / 32 ≤ rescaledPathBlockNorm normKT γ ∧
      τ_0 / 64 ≤ rescaledPathBlockNorm normKT γ - η

theorem check_rescaled_path_operator_block_bounds :
    RescaledPathOperatorBlockBoundsProp :=
  fun h_exp hγ0 hγ1 hτ0 h_norm hη =>
    rescaled_path_operator_block_bounds h_exp hγ0 hγ1 hτ0 h_norm hη

/-! ## Section 2: Concrete Numerical Consumers at `T = 2⁻¹⁶` and `|t| = 2⁻¹⁴` -/

/-- Concrete consumer at `t = 2⁻¹² = 1 / 4096` and `T = T_* = 2⁻¹⁶ = 1 / 65536`:
verifies exact boundary values and strict `< 1 / 2` logical ratio perturbation bound. -/
theorem concrete_dark_compiler_window_at_T_star :
    darkPolarSumDefect (1 / 4096) = 1 / 16 ∧
      darkOrthogonalDefect (1 / 4096) = 7 / 16 ∧
      darkLogicalRatioCoreDefect (1 / 65536) < 1 / 4 ∧
      Real.sqrt 2 * darkLogicalRatioCoreDefect (1 / 65536) < 1 / 2 := by
  have h_pert := dark_logical_ratio_perturbation_bound
    (by norm_num : (0 : ℝ) ≤ 1 / 65536)
    (by unfold smallTimeWindowTStar; norm_num : (1 : ℝ) / 65536 ≤ smallTimeWindowTStar)
  refine ⟨?_, ?_, h_pert.2.1, h_pert.2.2⟩
  · unfold darkPolarSumDefect; norm_num
  · unfold darkOrthogonalDefect; norm_num

/-- Concrete consumer for banded Givens rotation count at `N = 64, w = 8` and Cholesky
contraction at the critical threshold `f = 1 / 8, x = 1 / 4`. -/
theorem concrete_banded_givens_and_cholesky_threshold :
    bandedGivensCount 64 8 = 1024 ∧
      0 < bandedGivensCount 64 8 ∧
      choleskyContractionStep (1 / 8) (1 / 4) = 3 / 16 ∧
      (choleskyContractionStep (1 / 8) (1 / 4) ≤ (3 / 2) * (1 / 8)) := by
  refine ⟨rfl, bandedGivensCount_pos (by decide) (by decide), ?_, ?_⟩
  · unfold choleskyContractionStep; norm_num
  · unfold choleskyContractionStep; norm_num

/-- Concrete consumer at the operator-compiler boundary `t = 2⁻¹⁴ = 1 / 16384` and a concrete
Pythagorean singular value `c = 3 / 5` (`d_c = 4 / 5`). -/
theorem concrete_operator_compiler_at_t_2_neg_14 :
    operatorPolarSumDefect (1 / 16384) = 5 / 256 ∧
      bulkScaledGapDefect (1 / 16384) < 1 / 4 ∧
      15 / 4 < 4 - bulkScaledGapDefect (1 / 16384) ∧
      vacuumLossDilationComp (3 / 5) = 4 / 5 ∧
      (3 / 5 : ℝ) ^ 2 + (vacuumLossDilationComp (3 / 5)) ^ 2 = 1 := by
  have h_gap := bulk_scaled_gap_defect_lt_quarter
    (by unfold operatorAnalyticRadius; norm_num : |(1 : ℝ) / 16384| ≤ operatorAnalyticRadius)
  have h_unit := vacuum_loss_dilation_unitary_identities
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 : ℝ) / 5 ≤ 1)
  refine ⟨?_, h_gap.2.1, h_gap.2.2, ?_, h_unit.2.2.1⟩
  · unfold operatorPolarSumDefect; norm_num
  · unfold vacuumLossDilationComp
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)

/-! ## Section 3: Axiom Audit -/

#print axioms check_dark_polar_and_truncation_ratio_bounds
#print axioms check_dark_logical_ratio_perturbation_bound
#print axioms check_dark_logical_filter_success_lower_bound
#print axioms check_bandedGivensCount_pos
#print axioms check_cholesky_contraction_invariance
#print axioms check_bulk_scaled_gap_defect_lt_quarter
#print axioms check_vacuum_loss_dilation_unitary_identities
#print axioms check_rescaled_path_operator_block_bounds
#print axioms concrete_dark_compiler_window_at_T_star
#print axioms concrete_banded_givens_and_cholesky_threshold
#print axioms concrete_operator_compiler_at_t_2_neg_14

end QuantumAlgorithmResearchTests.LCHSGaussianPathCompilerRegression

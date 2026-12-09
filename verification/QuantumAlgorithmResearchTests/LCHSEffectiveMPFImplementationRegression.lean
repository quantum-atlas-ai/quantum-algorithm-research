import QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation
/-!
# LCHS Effective Well-Conditioned MPF Family & Paid Finite Implementation Regression

This regression module verifies the public declarations, independent `Prop` restatements,
concrete numerical consumers, and axiom footprints for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation.Regression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation

/-! ## Independent `Prop` Restatements -/

example :
    ∀ {m j q gap : ℝ},
      0 < m → 0 ≤ j → j ≤ m → 0 ≤ q → q ≤ m → 1 ≤ gap →
        0 ≤ chebyshevDenomPerturbation 2048 m j q gap ∧
          chebyshevDenomPerturbation 2048 m j q gap ≤ 10 / 2048 ∧
          (10 / 2048 : ℝ) < 1 / 2 ∧
          chebyshevDenomPerturbation 2048 m j q gap < 1 / 2 :=
  @chebyshevDenomPerturbation_le_and_lt_half

example :
    ∀ {m δ_j A_m B_m e_val H_m : ℝ} (m_nat : ℕ),
      0 < m →
      δ_j < 1 + 1 / 16 →
      0 ≤ A_m → A_m ≤ effectiveMPFWeightBound e_val H_m →
      0 ≤ B_m → B_m ≤ effectiveMPFLengthBound m_nat H_m →
        32 * chebyshevScaleConstant * m ^ 3 * sineApproximationWidth m = 1 / 16 ∧
          (δ_j < 17 / 16 ∧ (17 / 16 : ℝ) < 2 ∧ δ_j < 2) ∧
          (0 ≤ effectiveMPFWeightBound e_val H_m ∧
            0 ≤ effectiveMPFLengthBound m_nat H_m ∧
            A_m * B_m ≤ effectiveMPFWeightBound e_val H_m * effectiveMPFLengthBound m_nat H_m) :=
  @sine_ceiling_perturbation_and_mpf_product_bounds

example :
    ∀ (re_v im_v : ℝ) {alpha_Q zeta : ℝ},
      0 ≤ alpha_Q + zeta →
        (|re_v| + |im_v|) ^ 2 ≤ 2 * (re_v ^ 2 + im_v ^ 2) ∧
          0 ≤ cartesianRowMassUpperBound alpha_Q zeta ∧
          (cartesianRowMassUpperBound alpha_Q zeta) ^ 2 = 2 * (alpha_Q + zeta) ^ 2 :=
  @cartesian_lcu_two_dim_l1_l2_and_mass_bounds

example :
    ∀ (p B_x : ℕ) {z pi_err : ℝ},
      |z| ≤ (2 : ℝ) ^ B_x →
      |pi_err| ≤ (1 / 2 : ℝ) ^ (p + B_x + 9) →
        angleReductionError z pi_err ≤ (1 / 2 : ℝ) ^ (p + 8) :=
  @binary_select_angle_reduction_bound

example :
    ∀ {ε_state τ_0 S : ℝ},
      0 < ε_state → ε_state ≤ 1 → 0 < τ_0 → S ≤ 32 →
        finiteCompilerBlockError ε_state τ_0 S ≤ ε_state * τ_0 / 16 ∧
          (4 * finiteCompilerBlockError ε_state τ_0 S / τ_0 ≤ ε_state / 4 ∧
            ε_state / 4 < ε_state) ∧
          ((15 / 16) * τ_0 ≤ τ_0 - finiteCompilerBlockError ε_state τ_0 S ∧
            τ_0 / 64 ≤ (15 / 16) * τ_0) :=
  @finite_mpf_compiler_error_budget

example :
    ∀ {err_contour err_trap err_tail two_neg_b η e_val h pi_val : ℝ},
      err_contour ≤ two_neg_b →
      err_trap ≤ two_neg_b →
      err_tail ≤ two_neg_b →
      two_neg_b ≤ η / 64 →
      0 ≤ η →
      0 < e_val → h ≤ 1 → 3 < pi_val →
        (gaussianGridTotalError err_contour err_trap err_tail ≤ 3 * two_neg_b ∧
          3 * two_neg_b ≤ (3 / 64) * η ∧
          (3 / 64) * η ≤ η ∧
          gaussianGridTotalError err_contour err_trap err_tail ≤ η) ∧
          gaussianGridMassMajorant e_val h pi_val < 2 * e_val :=
  @gaussian_grid_error_and_mass_bounds

/-! ## Concrete Numerical Consumers -/

example :
    0 ≤ chebyshevDenomPerturbation 2048 4 3 2 2 ∧
      chebyshevDenomPerturbation 2048 4 3 2 2 ≤ 10 / 2048 ∧
      (10 / 2048 : ℝ) < 1 / 2 ∧
      chebyshevDenomPerturbation 2048 4 3 2 2 < 1 / 2 :=
  chebyshevDenomPerturbation_le_and_lt_half
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    32 * chebyshevScaleConstant * (4 : ℝ) ^ 3 * sineApproximationWidth 4 = 1 / 16 ∧
      ((33 / 32 : ℝ) < 17 / 16 ∧ (17 / 16 : ℝ) < 2 ∧ (33 / 32 : ℝ) < 2) ∧
      (0 ≤ effectiveMPFWeightBound 3 2 ∧
        0 ≤ effectiveMPFLengthBound 4 2 ∧
        (10 : ℝ) * 1000 ≤ effectiveMPFWeightBound 3 2 * effectiveMPFLengthBound 4 2) :=
  sine_ceiling_perturbation_and_mpf_product_bounds 4
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold effectiveMPFWeightBound; norm_num)
    (by norm_num)
    (by unfold effectiveMPFLengthBound; norm_num)

example :
    (|(3 : ℝ)| + |(-4 : ℝ)|) ^ 2 ≤ 2 * ((3 : ℝ) ^ 2 + (-4 : ℝ) ^ 2) ∧
      0 ≤ cartesianRowMassUpperBound 5 (1 / 4) ∧
      (cartesianRowMassUpperBound 5 (1 / 4)) ^ 2 = 2 * (5 + 1 / 4 : ℝ) ^ 2 :=
  cartesian_lcu_two_dim_l1_l2_and_mass_bounds 3 (-4) (by norm_num)

example :
    angleReductionError (7 : ℝ) ((1 / 2 : ℝ) ^ 14) ≤ (1 / 2 : ℝ) ^ (2 + 8) :=
  binary_select_angle_reduction_bound 2 3 (by norm_num) (by norm_num)

example :
    finiteCompilerBlockError (1 / 2) (1 / 4) 16 ≤ (1 / 2) * (1 / 4) / 16 ∧
      (4 * finiteCompilerBlockError (1 / 2) (1 / 4) 16 / (1 / 4) ≤ (1 / 2) / 4 ∧
        (1 / 2 : ℝ) / 4 < 1 / 2) ∧
      ((15 / 16) * (1 / 4) ≤ (1 / 4) - finiteCompilerBlockError (1 / 2) (1 / 4) 16 ∧
        (1 / 4 : ℝ) / 64 ≤ (15 / 16) * (1 / 4)) :=
  finite_mpf_compiler_error_budget (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    (gaussianGridTotalError (1 / 1024) (1 / 1024) (1 / 1024) ≤ 3 * (1 / 1024) ∧
      3 * (1 / 1024 : ℝ) ≤ (3 / 64) * (1 / 16) ∧
      (3 / 64 : ℝ) * (1 / 16) ≤ 1 / 16 ∧
      gaussianGridTotalError (1 / 1024) (1 / 1024) (1 / 1024) ≤ 1 / 16) ∧
      gaussianGridMassMajorant (272 / 100) (1 / 2) (314 / 100) < 2 * (272 / 100) :=
  gaussian_grid_error_and_mass_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Axiom Footprint Verification -/

#print axioms chebyshevDenomPerturbation_le_and_lt_half
#print axioms sine_ceiling_perturbation_and_mpf_product_bounds
#print axioms cartesian_lcu_two_dim_l1_l2_and_mass_bounds
#print axioms binary_select_angle_reduction_bound
#print axioms finite_mpf_compiler_error_budget
#print axioms gaussian_grid_error_and_mass_bounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation.Regression

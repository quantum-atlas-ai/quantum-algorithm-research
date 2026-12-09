import QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementationModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Effective Well-Conditioned MPF Family, Paid Finite Implementation, and Gaussian Baseline

This module proves the Chebyshev node denominator perturbation bound, sine lower-bound ceiling
perturbation and effective MPF weight/length bounds, the 2D `ℓ_1 / ℓ_2` Cartesian LCU mass bound,
the rational angle-reduction error bound, the conditional finite-input state-compiler error budget,
and the Gaussian baseline grid error and mass bounds from
`mpf_family.tex`,
`finite_implementation.tex`,
and
`gaussian_baseline.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation

/-! ## Section 1: Effective Well-Conditioned MPF Family (`mpf_family.tex`) -/

/-- For `0 < m`, `0 ≤ j ≤ m`, `0 ≤ q ≤ m`, `1 ≤ gap`, and `C = 2048`, the relative perturbation
`chebyshevDenomPerturbation 2048 m j q gap = 10 j q / (2048 m² gap)` satisfies
`≤ 10 / 2048 < 1 / 2` (`mpf_family.tex`, Theorem `thm:effective-mpf-family`, lines 76–80). -/
theorem chebyshevDenomPerturbation_le_and_lt_half
    {m j q gap : ℝ}
    (hm : 0 < m) (hj0 : 0 ≤ j) (hjm : j ≤ m)
    (hq0 : 0 ≤ q) (hqm : q ≤ m) (hgap : 1 ≤ gap) :
    0 ≤ chebyshevDenomPerturbation 2048 m j q gap ∧
      chebyshevDenomPerturbation 2048 m j q gap ≤ 10 / 2048 ∧
      (10 / 2048 : ℝ) < 1 / 2 ∧
      chebyshevDenomPerturbation 2048 m j q gap < 1 / 2 := by
  unfold chebyshevDenomPerturbation
  have h_denom_pos : 0 < 2048 * m ^ 2 * gap := by positivity
  have h_nonneg : 0 ≤ 10 * j * q / (2048 * m ^ 2 * gap) := by positivity
  have hjq_le : j * q ≤ m ^ 2 := by
    rw [sq]
    exact mul_le_mul hjm hqm hq0 (le_of_lt hm)
  have hm2_le : m ^ 2 ≤ m ^ 2 * gap := by
    nlinarith
  have h_le : 10 * j * q / (2048 * m ^ 2 * gap) ≤ 10 / 2048 := by
    rw [div_le_div_iff₀ h_denom_pos (by norm_num : (0 : ℝ) < 2048)]
    linarith
  refine ⟨h_nonneg, h_le, by norm_num, by linarith⟩

/-- Rational sine lower-bound ceiling perturbation `32 C m³ w = 1 / 16` (`δ_j < 17 / 16 < 2`) and
product resource bound `A_m B_m ≤ (2 e H_m) (4 C m² H_m + 2 m)` in
Theorem `thm:effective-mpf-family` (`mpf_family.tex`, lines 37–41 and 107–118). -/
theorem sine_ceiling_perturbation_and_mpf_product_bounds
    {m δ_j A_m B_m e_val H_m : ℝ} (m_nat : ℕ)
    (hm : 0 < m)
    (hδ : δ_j < 1 + 1 / 16)
    (hA0 : 0 ≤ A_m) (hA : A_m ≤ effectiveMPFWeightBound e_val H_m)
    (hB0 : 0 ≤ B_m) (hB : B_m ≤ effectiveMPFLengthBound m_nat H_m) :
    32 * chebyshevScaleConstant * m ^ 3 * sineApproximationWidth m = 1 / 16 ∧
      (δ_j < 17 / 16 ∧ (17 / 16 : ℝ) < 2 ∧ δ_j < 2) ∧
      (0 ≤ effectiveMPFWeightBound e_val H_m ∧
        0 ≤ effectiveMPFLengthBound m_nat H_m ∧
        A_m * B_m ≤ effectiveMPFWeightBound e_val H_m * effectiveMPFLengthBound m_nat H_m) := by
  unfold chebyshevScaleConstant sineApproximationWidth
  have hm3_ne : m ^ 3 ≠ 0 := by positivity
  have h_sine_eq : 32 * 2048 * m ^ 3 * ((1 / 1048576 : ℝ) / m ^ 3) = 1 / 16 := by
    calc
      32 * 2048 * m ^ 3 * ((1 / 1048576 : ℝ) / m ^ 3)
        = (1 / 16 : ℝ) * (m ^ 3 / m ^ 3) := by ring
      _ = (1 / 16 : ℝ) * 1 := by rw [div_self hm3_ne]
      _ = 1 / 16 := mul_one _
  have hW_nonneg : 0 ≤ effectiveMPFWeightBound e_val H_m := le_trans hA0 hA
  have hL_nonneg : 0 ≤ effectiveMPFLengthBound m_nat H_m := le_trans hB0 hB
  have h_prod :
      A_m * B_m ≤ effectiveMPFWeightBound e_val H_m * effectiveMPFLengthBound m_nat H_m :=
    mul_le_mul hA hB hB0 hW_nonneg
  refine ⟨h_sine_eq, ⟨by linarith, by norm_num, by linarith⟩, ⟨hW_nonneg, hL_nonneg, h_prod⟩⟩

/-! ## Section 2: Paid Finite Implementation & Cartesian LCU (`finite_implementation.tex`) -/

/-- Two-dimensional `ℓ_1 / ℓ_2` inequality `(|re_v| + |im_v|)² ≤ 2 (re_v² + im_v²)` and squared
Cartesian row mass identity `(√2 (α_Q + ζ))² = 2 (α_Q + ζ)²` in Lemma `lem:cartesian-lcu`
(`finite_implementation.tex`, lines 96–100 and 108–109). -/
theorem cartesian_lcu_two_dim_l1_l2_and_mass_bounds
    (re_v im_v : ℝ) {alpha_Q zeta : ℝ} (h_sum : 0 ≤ alpha_Q + zeta) :
    (|re_v| + |im_v|) ^ 2 ≤ 2 * (re_v ^ 2 + im_v ^ 2) ∧
      0 ≤ cartesianRowMassUpperBound alpha_Q zeta ∧
      (cartesianRowMassUpperBound alpha_Q zeta) ^ 2 = 2 * (alpha_Q + zeta) ^ 2 := by
  unfold cartesianRowMassUpperBound
  have h_diff_sq :
      2 * (re_v ^ 2 + im_v ^ 2) - (|re_v| + |im_v|) ^ 2 = (|re_v| - |im_v|) ^ 2 := by
    calc
      2 * (re_v ^ 2 + im_v ^ 2) - (|re_v| + |im_v|) ^ 2
        = 2 * (|re_v| ^ 2 + |im_v| ^ 2) - (|re_v| + |im_v|) ^ 2 := by
        rw [sq_abs, sq_abs]
      _ = (|re_v| - |im_v|) ^ 2 := by ring
  have h_sq_nonneg : 0 ≤ (|re_v| - |im_v|) ^ 2 := sq_nonneg _
  have h_l1_l2 : (|re_v| + |im_v|) ^ 2 ≤ 2 * (re_v ^ 2 + im_v ^ 2) := by
    linarith
  have h_mass_nonneg : 0 ≤ Real.sqrt 2 * (alpha_Q + zeta) := by positivity
  have h_mass_sq : (Real.sqrt 2 * (alpha_Q + zeta)) ^ 2 = 2 * (alpha_Q + zeta) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨h_l1_l2, h_mass_nonneg, h_mass_sq⟩

/-- Rational angle-reduction error bound `2 |z| |π - π̂| ≤ 2⁻(p + 8)` when `|z| ≤ 2^(B_x)` and
`|π - π̂| ≤ 2⁻(p + B_x + 9)` in Lemma `lem:binary-select`
(`finite_implementation.tex`, lines 151–156). -/
theorem binary_select_angle_reduction_bound
    (p B_x : ℕ) {z pi_err : ℝ}
    (hz : |z| ≤ (2 : ℝ) ^ B_x)
    (hpi : |pi_err| ≤ (1 / 2 : ℝ) ^ (p + B_x + 9)) :
    angleReductionError z pi_err ≤ (1 / 2 : ℝ) ^ (p + 8) := by
  unfold angleReductionError
  have h_prod :
      2 * |z| * |pi_err| ≤ 2 * (2 : ℝ) ^ B_x * (1 / 2 : ℝ) ^ (p + B_x + 9) := by
    have h1 : 2 * |z| ≤ 2 * (2 : ℝ) ^ B_x := by linarith
    exact mul_le_mul h1 hpi (abs_nonneg pi_err) (by positivity)
  have h_two_cancel : (2 : ℝ) ^ B_x * (1 / 2 : ℝ) ^ B_x = 1 := by
    rw [← mul_pow]
    norm_num
  have h_rhs_eq :
      2 * (2 : ℝ) ^ B_x * (1 / 2 : ℝ) ^ (p + B_x + 9) = (1 / 2 : ℝ) ^ (p + 8) := by
    rw [show p + B_x + 9 = (p + 8) + B_x + 1 by omega, pow_add, pow_add]
    calc
      2 * (2 : ℝ) ^ B_x * ((1 / 2 : ℝ) ^ (p + 8) * (1 / 2 : ℝ) ^ B_x * (1 / 2 : ℝ) ^ 1)
        = ((2 : ℝ) ^ B_x * (1 / 2 : ℝ) ^ B_x) * (1 / 2 : ℝ) ^ (p + 8) := by ring
      _ = 1 * (1 / 2 : ℝ) ^ (p + 8) := by rw [h_two_cancel]
      _ = (1 / 2 : ℝ) ^ (p + 8) := one_mul _
  linarith

/-- Conditional finite-input state-compiler error budget in Theorem `thm:finite-mpf-compiler`
(`finite_implementation.tex`, lines 197–266):
for `0 < ε_state ≤ 1`, `0 < τ_0`, and Cartesian row mass `0 ≤ S ≤ 32`:
1. `finiteCompilerBlockError ε_state τ_0 S ≤ ε_state * τ_0 / 16`,
2. Normalized output trace-norm error bound `4 * finiteCompilerBlockError ε_state τ_0 S / τ_0 ≤ ε_state / 4 < ε_state`,
3. Successful output amplitude lower bound `τ_0 - finiteCompilerBlockError ε_state τ_0 S ≥ (15 / 16) τ_0 ≥ τ_0 / 64`. -/
theorem finite_mpf_compiler_error_budget
    {ε_state τ_0 S : ℝ}
    (hε0 : 0 < ε_state) (hε1 : ε_state ≤ 1)
    (hτ : 0 < τ_0) (hS : S ≤ 32) :
    finiteCompilerBlockError ε_state τ_0 S ≤ ε_state * τ_0 / 16 ∧
      (4 * finiteCompilerBlockError ε_state τ_0 S / τ_0 ≤ ε_state / 4 ∧
        ε_state / 4 < ε_state) ∧
      ((15 / 16) * τ_0 ≤ τ_0 - finiteCompilerBlockError ε_state τ_0 S ∧
        τ_0 / 64 ≤ (15 / 16) * τ_0) := by
  have h_prod_pos : 0 < ε_state * τ_0 := mul_pos hε0 hτ
  have h_block_le : finiteCompilerBlockError ε_state τ_0 S ≤ ε_state * τ_0 / 16 := by
    unfold finiteCompilerBlockError
    have hS_mul :
        S * (ε_state * τ_0 / 2048) ≤ 32 * (ε_state * τ_0 / 2048) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    linarith
  have h_norm_le : 4 * finiteCompilerBlockError ε_state τ_0 S / τ_0 ≤ ε_state / 4 := by
    rw [div_le_iff₀ hτ]
    linarith
  have h_block_le_τ16 : finiteCompilerBlockError ε_state τ_0 S ≤ τ_0 / 16 := by
    have h_eps_τ : ε_state * τ_0 / 16 ≤ 1 * τ_0 / 16 := by
      have h_mul := mul_le_mul_of_nonneg_right hε1 (le_of_lt hτ)
      linarith
    linarith
  refine ⟨h_block_le, ⟨h_norm_le, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ## Section 3: Gaussian Baseline Grid (`gaussian_baseline.tex`) -/

/-- Three-part Gaussian quadrature error sum bound `≤ 3 · 2⁻ᵇ ≤ (3 / 64) η ≤ η` and `ℓ_1` mass
majorant bound `e (1 + h / π) < 2 e` in Proposition `prop:gaussian-grid`
(`gaussian_baseline.tex`, lines 21–24 and 38–55). -/
theorem gaussian_grid_error_and_mass_bounds
    {err_contour err_trap err_tail two_neg_b η e_val h pi_val : ℝ}
    (h_cont : err_contour ≤ two_neg_b)
    (h_trap : err_trap ≤ two_neg_b)
    (h_tail : err_tail ≤ two_neg_b)
    (h_b : two_neg_b ≤ η / 64)
    (hη : 0 ≤ η)
    (he : 0 < e_val) (hh : h ≤ 1) (hpi : 3 < pi_val) :
    (gaussianGridTotalError err_contour err_trap err_tail ≤ 3 * two_neg_b ∧
      3 * two_neg_b ≤ (3 / 64) * η ∧
      (3 / 64) * η ≤ η ∧
      gaussianGridTotalError err_contour err_trap err_tail ≤ η) ∧
      gaussianGridMassMajorant e_val h pi_val < 2 * e_val := by
  unfold gaussianGridTotalError gaussianGridMassMajorant
  have h_pi_pos : 0 < pi_val := by linarith
  have h_div_lt : h / pi_val < 1 := (div_lt_one h_pi_pos).mpr (by linarith)
  have h_mass_lt : e_val * (1 + h / pi_val) < 2 * e_val := by
    nlinarith
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, h_mass_lt⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.EffectiveMPFImplementation

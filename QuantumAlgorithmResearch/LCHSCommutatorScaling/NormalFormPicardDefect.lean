import QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefectModel
/-!
# Finite-Horizon Flow Residual and Truncated Normal-Form Picard Defect — Theorems

This module proves the mathematical statements of Proposition `prop:normal-form-picard-defect`
(`general_graph_normal_form.tex`,
lines 973–1138):
1. Exact jet cancellation of the full-line rotated Picard residuals `R_{[2], ∞}(ω)` and
   `R_{[3], ∞}(ω)` (Eq. `eq:full-line-picard-jet-cancellation`).
2. Cauchy analytic Taylor remainder bounds in the Banach scale `{B_μ}_{μ > 0}`.
3. Nonnegativity, vanishing at `ω = 0`, logarithmic horizon matching, and extensive `O(N)`
   global operator-norm bounds for the finite-horizon Picard flow defect
   (Eqs. `eq:banach-scale-picard-defect-bounds` and `eq:extensive-picard-defect-bounds`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect

open scoped BigOperators

/-! ## Section 1: Exact Jet Cancellation of the Full-Line Rotated Residual -/

/-- Exact quadratic jet cancellation (Eq. `eq:full-line-picard-jet-cancellation`):
`fullLinePicardResidual2 ω Q2 Q3 rem3 = -3 * ω ^ 2 * Q3 - rem3`. -/
theorem fullLinePicardResidual2_eq (ω Q2 Q3 rem3 : ℝ) :
    fullLinePicardResidual2 ω Q2 Q3 rem3 = -3 * ω ^ 2 * Q3 - rem3 := by
  unfold fullLinePicardResidual2 truncatedNormalFormDeriv2 fullLineFlowJet2
  ring

/-- Exact cubic jet cancellation (Eq. `eq:full-line-picard-jet-cancellation`):
`fullLinePicardResidual3 ω Q2 Q3 rem3 = -rem3`. -/
theorem fullLinePicardResidual3_eq (ω Q2 Q3 rem3 : ℝ) :
    fullLinePicardResidual3 ω Q2 Q3 rem3 = -rem3 := by
  unfold fullLinePicardResidual3 truncatedNormalFormDeriv3 fullLineFlowJet2
  ring

/-- Triangle-inequality bound for the quadratic full-line Picard residual:
`|fullLinePicardResidual2 ω Q2 Q3 rem3| ≤ 3 * ω ^ 2 * |Q3| + |rem3|`. -/
theorem abs_fullLinePicardResidual2_le (ω Q2 Q3 rem3 : ℝ) :
    |fullLinePicardResidual2 ω Q2 Q3 rem3| ≤ 3 * ω ^ 2 * |Q3| + |rem3| := by
  have h_eq : fullLinePicardResidual2 ω Q2 Q3 rem3 = -(3 * ω ^ 2 * Q3 + rem3) := by
    rw [fullLinePicardResidual2_eq]
    ring
  rw [h_eq, abs_neg]
  have h_tri := abs_add_le (3 * ω ^ 2 * Q3) rem3
  have h_term : |3 * ω ^ 2 * Q3| = 3 * ω ^ 2 * |Q3| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * ω ^ 2)]
  linarith

/-- Absolute value of the cubic full-line Picard residual:
`|fullLinePicardResidual3 ω Q2 Q3 rem3| = |rem3|`. -/
theorem abs_fullLinePicardResidual3_eq (ω Q2 Q3 rem3 : ℝ) :
    |fullLinePicardResidual3 ω Q2 Q3 rem3| = |rem3| := by
  rw [fullLinePicardResidual3_eq, abs_neg]

/-! ## Section 2: Cauchy Analytic Taylor Remainder Bound in the Banach Scale -/

/-- Standard telescoping identity `(1 - r) * ∑_{k=0}^K r^k = 1 - r^{K + 1}`. -/
theorem one_sub_mul_geom_sum (r : ℝ) :
    ∀ K : ℕ, (1 - r) * (∑ k ∈ Finset.range (K + 1), r ^ k) = 1 - r ^ (K + 1)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum r K]
    ring

/-- Partial geometric series upper bound `∑_{k=0}^K r^k ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), r ^ k) ≤ 1 / (1 - r) := by
  have h_sub : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h_sub, mul_comm, one_sub_mul_geom_sum]
  have h_pow : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 (K + 1)
  linarith

/-- Cauchy Taylor remainder partial sum bound (`general_graph_normal_form.tex`, line 1134):
for `0 ≤ M_*`, `0 < ω_*`, and `0 ≤ u < ω_*`,
`cauchyTailPartialSum M_* ω_* u m K ≤ cauchyTailBound M_* ω_* u m`. -/
theorem cauchyTailPartialSum_le_bound {M_star ω_star u : ℝ} (m K : ℕ)
    (hM : 0 ≤ M_star) (hω_star : 0 < ω_star) (hu0 : 0 ≤ u) (hu1 : u < ω_star) :
    cauchyTailPartialSum M_star ω_star u m K ≤ cauchyTailBound M_star ω_star u m := by
  unfold cauchyTailPartialSum cauchyTailBound
  set r : ℝ := u / ω_star
  have hr0 : 0 ≤ r := div_nonneg hu0 hω_star.le
  have hr1 : r < 1 := (div_lt_one hω_star).mpr hu1
  have h_factor :
      (∑ k ∈ Finset.range (K + 1), M_star * r ^ (m + k)) =
        (M_star * r ^ m) * (∑ k ∈ Finset.range (K + 1), r ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_add, mul_assoc]
  rw [h_factor]
  have h_geom := geom_sum_le_inv_one_sub hr0 hr1 K
  have h_pref_nonneg : 0 ≤ M_star * r ^ m := mul_nonneg hM (pow_nonneg hr0 m)
  calc
    (M_star * r ^ m) * (∑ k ∈ Finset.range (K + 1), r ^ k)
      ≤ (M_star * r ^ m) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left h_geom h_pref_nonneg
    _ = (M_star / (ω_star ^ m * (1 - r))) * u ^ m := by
        dsimp only [r]
        rw [div_pow, ← div_div]
        ring

/-- Half-disk Cauchy Taylor remainder bound (`general_graph_normal_form.tex`, line 1134):
when `0 ≤ M_*`, `0 < ω_*`, `0 ≤ u ≤ ω_* / 2`,
`cauchyTailBound M_* ω_* u m ≤ (2 * M_* / ω_* ^ m) * u ^ m`. -/
theorem cauchyTailBound_le_two_mul {M_star ω_star u : ℝ} (m : ℕ)
    (hM : 0 ≤ M_star) (hω_star : 0 < ω_star) (hu0 : 0 ≤ u) (hu_half : u ≤ ω_star / 2) :
    cauchyTailBound M_star ω_star u m ≤ (2 * M_star / ω_star ^ m) * u ^ m := by
  unfold cauchyTailBound
  have h_ratio_le : u / ω_star ≤ 1 / 2 := by
    rw [div_le_iff₀ hω_star]
    linarith
  have h_one_sub : (1 / 2 : ℝ) ≤ 1 - u / ω_star := by linarith
  have h_pow_pos : 0 < ω_star ^ m := pow_pos hω_star m
  have h_inv_le : 1 / (1 - u / ω_star) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - u / ω_star)]
    linarith
  have h_coeff : M_star / (ω_star ^ m * (1 - u / ω_star)) ≤ 2 * M_star / ω_star ^ m := by
    calc
      M_star / (ω_star ^ m * (1 - u / ω_star))
        = (M_star / ω_star ^ m) * (1 / (1 - u / ω_star)) := by
          rw [← div_div, div_eq_mul_one_div]
      _ ≤ (M_star / ω_star ^ m) * 2 :=
          mul_le_mul_of_nonneg_left h_inv_le (div_nonneg hM h_pow_pos.le)
      _ = 2 * M_star / ω_star ^ m := by ring
  exact mul_le_mul_of_nonneg_right h_coeff (pow_nonneg hu0 m)

/-! ## Section 3: Finite-Horizon Picard Defect Core-Norm & Extensive Global Norm Bounds -/

/-- Nonnegativity of `picardDefectCoreBound m C_m C_tail T_star ω` for `0 ≤ C_m` and `0 ≤ C_tail`. -/
theorem picardDefectCoreBound_nonneg (m : ℕ) {C_m C_tail T_star ω : ℝ}
    (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail) :
    0 ≤ picardDefectCoreBound m C_m C_tail T_star ω := by
  unfold picardDefectCoreBound
  positivity

/-- Nonnegativity of `picardDefectGlobalBound m C_m C_tail T_star ω N` for `0 ≤ C_m` and `0 ≤ C_tail`. -/
theorem picardDefectGlobalBound_nonneg (m : ℕ) {C_m C_tail T_star ω : ℝ} (N : ℕ)
    (hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail) :
    0 ≤ picardDefectGlobalBound m C_m C_tail T_star ω N := by
  unfold picardDefectGlobalBound
  have h_core := picardDefectCoreBound_nonneg m (T_star := T_star) (ω := ω) hCm hCtail
  positivity

/-- Vanishing of the finite-horizon Picard defect bound at `ω = 0` for `1 ≤ m`
(`general_graph_normal_form.tex`, line 1099). -/
theorem picardDefectCoreBound_zero {m : ℕ} (hm : 1 ≤ m) (C_m C_tail T_star : ℝ) :
    picardDefectCoreBound m C_m C_tail T_star 0 = 0 := by
  unfold picardDefectCoreBound
  have hm_ne : m ≠ 0 := by omega
  simp [zero_pow hm_ne]

/-- Logarithmic horizon matching: when `1 ≤ m`, `0 ≤ C_m`, `0 ≤ C_tail`, and
`exp(-2 π T_*) ≤ |ω|^{m - 1}`, the finite-horizon Picard defect core-norm bound satisfies
`picardDefectCoreBound m C_m C_tail T_star ω ≤ (C_m + C_tail) * |ω| ^ m`. -/
theorem picardDefectCoreBound_le_combined_pow {m : ℕ} {C_m C_tail T_star ω : ℝ}
    (hm : 1 ≤ m) (_hCm : 0 ≤ C_m) (hCtail : 0 ≤ C_tail)
    (h_tail : Real.exp (-2 * Real.pi * T_star) ≤ |ω| ^ (m - 1)) :
    picardDefectCoreBound m C_m C_tail T_star ω ≤ (C_m + C_tail) * |ω| ^ m := by
  unfold picardDefectCoreBound
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have h_exp_omega : Real.exp (-2 * Real.pi * T_star) * |ω| ≤ |ω| ^ m := by
    calc
      Real.exp (-2 * Real.pi * T_star) * |ω|
        ≤ |ω| ^ (m - 1) * |ω| :=
          mul_le_mul_of_nonneg_right h_tail (abs_nonneg ω)
      _ = |ω| ^ (m - 1 + 1) := by rw [← pow_succ]
      _ = |ω| ^ m := by rw [hm_eq]
  have h_tail_term :
      C_tail * Real.exp (-2 * Real.pi * T_star) * |ω| ≤ C_tail * |ω| ^ m := by
    calc
      C_tail * Real.exp (-2 * Real.pi * T_star) * |ω|
        = C_tail * (Real.exp (-2 * Real.pi * T_star) * |ω|) := by ring
      _ ≤ C_tail * |ω| ^ m := mul_le_mul_of_nonneg_left h_exp_omega hCtail
  linarith

/-- Extensive global operator-norm bound for the finite-horizon Picard flow residual
(Eq. `eq:extensive-picard-defect-bounds`, lines 1051–1060):
when `1 ≤ μ''`, `0 ≤ rCoreNorm`, `rNorm ≤ exp(-μ'') * rCoreNorm * N`, and
`rCoreNorm ≤ picardDefectCoreBound m C_m C_tail T_star ω`, we have
`rNorm ≤ picardDefectGlobalBound m C_m C_tail T_star ω N`. -/
theorem picardDefect_extensive_global_bound
    (m : ℕ) {C_m C_tail T_star ω μ'' rNorm rCoreNorm : ℝ} (N : ℕ)
    (hμ'' : 1 ≤ μ'') (hrCore0 : 0 ≤ rCoreNorm)
    (hrNorm : rNorm ≤ Real.exp (-μ'') * rCoreNorm * (N : ℝ))
    (hrCore : rCoreNorm ≤ picardDefectCoreBound m C_m C_tail T_star ω) :
    rNorm ≤ picardDefectGlobalBound m C_m C_tail T_star ω N := by
  unfold picardDefectGlobalBound
  have h_exp : Real.exp (-μ'') ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have h_prod :
      Real.exp (-μ'') * rCoreNorm ≤
        Real.exp (-1) * picardDefectCoreBound m C_m C_tail T_star ω :=
    mul_le_mul h_exp hrCore hrCore0 (Real.exp_pos (-1)).le
  exact hrNorm.trans (mul_le_mul_of_nonneg_right h_prod (Nat.cast_nonneg N))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NormalFormPicardDefect

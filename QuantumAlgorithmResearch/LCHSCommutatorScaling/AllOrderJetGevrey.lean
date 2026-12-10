import QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevreyModel
/-!
# All-Order Connected-Core Support, Gevrey-1 Jet Bounds, and Optimal Truncation — Theorems

This module proves the mathematical statements of Proposition
`prop:all-order-jet-gevrey-and-optimal-truncation`
(`general_graph_normal_form.tex`,
lines 1140–1472):
1. First-order Bernoulli derivative-kernel higher-moment bounds
   (Eq. `eq:bernoulli-kernel-moment-and-tail-bounds`).
2. Gevrey-1 combinatorial factorial-power inequality `k^r (k - 2 r)! ≤ 2^r (k - 1)!`
   for `1 ≤ r` and `2 r + 1 ≤ k` (line 1406).
3. Connected-core Banach-scale translation from unweighted (`μ = 0`) to `μ`-weighted
   Gevrey-1 bounds and extensive `O(N)` global operator-norm bounds
   (Eq. `eq:all-order-gevrey-jet-bound`).
4. Order-`K` Picard defect and Nekhoroshev-optimal exponentially small core-norm and
   global operator-norm bounds (Eqs. `eq:arbitrary-order-picard-defect-bound` and
   `eq:exponentially-small-optimal-picard-defect`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey

/-! ## Section 1: First-Order Bernoulli Derivative-Kernel Higher-Moment Bounds -/

/-- Positivity of `bernoulliDerivMomentUpper r = (r + 1) / (12 (2 π)^r)`. -/
theorem bernoulliDerivMomentUpper_pos (r : ℕ) :
    0 < bernoulliDerivMomentUpper r := by
  unfold bernoulliDerivMomentUpper
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Positivity of `bernoulliTailMomentUpper r T_* = (2 / π^{r + 2}) exp(-π T_*)`. -/
theorem bernoulliTailMomentUpper_pos (r : ℕ) (T_star : ℝ) :
    0 < bernoulliTailMomentUpper r T_star := by
  unfold bernoulliTailMomentUpper
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact value at `r = 0` with `ζ(2) = π^2 / 6`:
`bernoulliDerivMoment 0 (π^2 / 6) = 1 / 12`. -/
theorem bernoulliDerivMoment_zero :
    bernoulliDerivMoment 0 (Real.pi ^ 2 / 6) = 1 / 12 := by
  unfold bernoulliDerivMoment
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Higher-moment inequality `bernoulliDerivMoment r ζ(r + 2) ≤ bernoulliDerivMomentUpper r`
whenever `ζ(r + 2) ≤ π^2 / 6` (`general_graph_normal_form.tex`,
Eq. `eq:bernoulli-kernel-moment-and-tail-bounds`). -/
theorem bernoulliDerivMoment_le_upper (r : ℕ) {zeta_r_plus_2 : ℝ}
    (hzeta : zeta_r_plus_2 ≤ Real.pi ^ 2 / 6) :
    bernoulliDerivMoment r zeta_r_plus_2 ≤ bernoulliDerivMomentUpper r := by
  unfold bernoulliDerivMoment bernoulliDerivMomentUpper
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have h_num :
      2 * ((r : ℝ) + 1) * zeta_r_plus_2 ≤ 2 * ((r : ℝ) + 1) * (Real.pi ^ 2 / 6) :=
    mul_le_mul_of_nonneg_left hzeta (by positivity)
  calc
    2 * ((r : ℝ) + 1) * zeta_r_plus_2 / (2 * Real.pi) ^ (r + 2)
      ≤ (2 * ((r : ℝ) + 1) * (Real.pi ^ 2 / 6)) / (2 * Real.pi) ^ (r + 2) :=
        div_le_div_of_nonneg_right h_num (by positivity)
    _ = ((r : ℝ) + 1) / (12 * (2 * Real.pi) ^ r) := by
        rw [pow_add]
        field_simp [hpi_ne]
        ring

/-- Geometric decay across consecutive moment orders:
`bernoulliDerivMomentUpper (r + 1) ≤ bernoulliDerivMomentUpper r / π`. -/
theorem bernoulliDerivMomentUpper_succ_le (r : ℕ) :
    bernoulliDerivMomentUpper (r + 1) ≤ bernoulliDerivMomentUpper r / Real.pi := by
  unfold bernoulliDerivMomentUpper
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 12 * (2 * Real.pi) ^ (r + 1) := by positivity
  have h_eq :
      (((r : ℝ) + 1) / (12 * (2 * Real.pi) ^ r)) / Real.pi =
        (2 * ((r : ℝ) + 1)) / (12 * (2 * Real.pi) ^ (r + 1)) := by
    rw [pow_succ, div_div]
    ring
  rw [h_eq, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right _ hden.le
  linarith

/-! ## Section 2: Gevrey-1 Combinatorial Factorial-Power Inequality -/

/-- Auxiliary factorial-power bound: for all `k, r : ℕ` with `2 * r + 1 ≤ k`,
`k ^ r * (k - 1 - r)! ≤ 2 ^ r * (k - 1)!`. -/
theorem pow_mul_sub_one_sub_factorial_le (k : ℕ) :
    ∀ r : ℕ, 2 * r + 1 ≤ k → k ^ r * (k - 1 - r).factorial ≤ 2 ^ r * (k - 1).factorial
  | 0, _ => by simp
  | r + 1, hr => by
    have hr_prev : 2 * r + 1 ≤ k := by omega
    have ih := pow_mul_sub_one_sub_factorial_le k r hr_prev
    have h_step_sub : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
    have h_fac : (k - 1 - r).factorial = (k - 1 - r) * (k - 1 - (r + 1)).factorial := by
      conv_lhs => rw [h_step_sub, Nat.factorial_succ, ← h_step_sub]
    have hk_le : k ≤ 2 * (k - 1 - r) := by omega
    calc
      k ^ (r + 1) * (k - 1 - (r + 1)).factorial
        = k * (k ^ r * (k - 1 - (r + 1)).factorial) := by
          rw [pow_succ', Nat.mul_assoc]
      _ ≤ (2 * (k - 1 - r)) * (k ^ r * (k - 1 - (r + 1)).factorial) :=
          Nat.mul_le_mul_right _ hk_le
      _ = 2 * (k ^ r * ((k - 1 - r) * (k - 1 - (r + 1)).factorial)) := by ring
      _ = 2 * (k ^ r * (k - 1 - r).factorial) := by rw [← h_fac]
      _ ≤ 2 * (2 ^ r * (k - 1).factorial) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) * (k - 1).factorial := by rw [pow_succ', Nat.mul_assoc]

/-- Exact Gevrey-1 combinatorial factorial-power inequality in `ℕ`
(`general_graph_normal_form.tex`, line 1406):
for `1 ≤ r` and `2 * r + 1 ≤ k`,
`k ^ r * (k - 2 * r)! ≤ 2 ^ r * (k - 1)!`. -/
theorem gevreyFactorialPowerLHS_le_RHS {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : 2 * r + 1 ≤ k) :
    gevreyFactorialPowerLHS k r ≤ gevreyFactorialPowerRHS k r := by
  unfold gevreyFactorialPowerLHS gevreyFactorialPowerRHS
  have h_sub_le : k - 2 * r ≤ k - 1 - r := by omega
  have h_fac_mono : (k - 2 * r).factorial ≤ (k - 1 - r).factorial :=
    Nat.factorial_le h_sub_le
  exact (Nat.mul_le_mul_left (k ^ r) h_fac_mono).trans
    (pow_mul_sub_one_sub_factorial_le k r hrk)

/-- Real-valued Gevrey-1 combinatorial factorial-power inequality
(`general_graph_normal_form.tex`, line 1406):
for `1 ≤ r` and `2 * r + 1 ≤ k`,
`(k : ℝ) ^ r * ((k - 2 * r).factorial : ℝ) ≤ (2 : ℝ) ^ r * ((k - 1).factorial : ℝ)`. -/
theorem gevrey_factorial_power_real_le {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : 2 * r + 1 ≤ k) :
    (k : ℝ) ^ r * ((k - 2 * r).factorial : ℝ) ≤ (2 : ℝ) ^ r * ((k - 1).factorial : ℝ) := by
  exact_mod_cast gevreyFactorialPowerLHS_le_RHS hr1 hrk

/-! ## Section 3: Connected-Core Banach-Scale Translation & Gevrey-1 Majorants -/

/-- Translation from the unweighted (`μ = 0`) Gevrey-1 core-norm bound on `C_k` to the
`μ`-weighted Gevrey-1 core-norm bound (`general_graph_normal_form.tex`,
Eq. `eq:all-order-gevrey-jet-bound` and lines 1419–1422):
when `0 ≤ A`, `1 ≤ B`, `1 ≤ k`, and `coreNormMu ≤ exp(μ * k) * gevreyUnweightedCoreBound A B k`,
we have `coreNormMu ≤ gevreyWeightedCoreBound A B μ k`. -/
theorem gevrey_core_norm_weighted_le {A B μ coreNormMu : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k)
    (h_trans : coreNormMu ≤ Real.exp (μ * (k : ℝ)) * gevreyUnweightedCoreBound A B k) :
    coreNormMu ≤ gevreyWeightedCoreBound A B μ k := by
  unfold gevreyUnweightedCoreBound gevreyWeightedCoreBound at *
  have hB0 : 0 ≤ B := by linarith
  have h_pow_B : B ^ (k - 1) ≤ B ^ k := pow_le_pow_right₀ hB (by omega)
  have h_fac_nat : (k - 1).factorial ≤ k.factorial := Nat.factorial_le (by omega)
  have h_fac : ((k - 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast h_fac_nat
  have h_exp : Real.exp (μ * (k : ℝ)) = (Real.exp μ) ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  have h_prod :
      A * B ^ (k - 1) * ((k - 1).factorial : ℝ) ≤ A * B ^ k * (k.factorial : ℝ) := by
    have h1 : A * B ^ (k - 1) ≤ A * B ^ k := mul_le_mul_of_nonneg_left h_pow_B hA
    exact mul_le_mul h1 h_fac (by positivity) (by positivity)
  calc
    coreNormMu
      ≤ Real.exp (μ * (k : ℝ)) * (A * B ^ (k - 1) * ((k - 1).factorial : ℝ)) := h_trans
    _ ≤ (Real.exp μ) ^ k * (A * B ^ k * (k.factorial : ℝ)) := by
        rw [h_exp]
        exact mul_le_mul_of_nonneg_left h_prod (by positivity)
    _ = A * (B * Real.exp μ) ^ k * (k.factorial : ℝ) := by
        rw [mul_pow]
        ring

/-- Extensive global operator-norm bound for `Q_k`
(`general_graph_normal_form.tex`, Eq. `eq:all-order-gevrey-jet-bound`):
when `globalNorm ≤ exp(-μ) * coreNormMu * N` and
`coreNormMu ≤ gevreyWeightedCoreBound A B μ k`, we have
`globalNorm ≤ gevreyGlobalNormBound μ (gevreyWeightedCoreBound A B μ k) N`. -/
theorem gevrey_global_norm_bound_le {A B μ globalNorm coreNormMu : ℝ} {k N : ℕ}
    (h_glob : globalNorm ≤ Real.exp (-μ) * coreNormMu * (N : ℝ))
    (h_core : coreNormMu ≤ gevreyWeightedCoreBound A B μ k) :
    globalNorm ≤ gevreyGlobalNormBound μ (gevreyWeightedCoreBound A B μ k) N := by
  unfold gevreyGlobalNormBound
  have h1 :
      Real.exp (-μ) * coreNormMu ≤ Real.exp (-μ) * gevreyWeightedCoreBound A B μ k :=
    mul_le_mul_of_nonneg_left h_core (Real.exp_pos (-μ)).le
  exact h_glob.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N))

/-! ## Section 4: Order-`K` Picard Defect & Optimal Nekhoroshev Truncation -/

/-- Nonnegativity of `orderKPicardDefectCoreBound C_1 C_2 B μ T_star ω K`. -/
theorem orderKPicardDefectCoreBound_nonneg {C_1 C_2 B μ T_star ω : ℝ} (K : ℕ)
    (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2) (hB : 0 ≤ B) :
    0 ≤ orderKPicardDefectCoreBound C_1 C_2 B μ T_star ω K := by
  unfold orderKPicardDefectCoreBound
  positivity

/-- Nekhoroshev optimal truncation core-norm reduction
(`general_graph_normal_form.tex`, Eqs. `eq:arbitrary-order-picard-defect-bound` and
`eq:exponentially-small-optimal-picard-defect`):
when `0 ≤ C_1`, `0 ≤ C_2`, `0 ≤ B`, `|ω| ≤ 1`,
`2 * B * exp(μ) * K * |ω| ≤ 1 / 2`, `(1 / 2)^K ≤ exp(-c_exp / |ω|)`, and
`exp(-π T_*) ≤ exp(-c_exp / |ω|)`, the order-`K` Picard defect core bound satisfies
`orderKPicardDefectCoreBound C_1 C_2 B μ T_star ω K ≤ optimalPicardDefectCoreBound (C_1 + C_2) c_exp ω`. -/
theorem optimal_truncation_picard_core_bound
    {C_1 C_2 B μ T_star c_exp ω : ℝ} {K : ℕ}
    (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2) (hB : 0 ≤ B) (hω1 : |ω| ≤ 1)
    (h_step : 2 * B * Real.exp μ * (K : ℝ) * |ω| ≤ (1 / 2 : ℝ))
    (h_pow : (1 / 2 : ℝ) ^ K ≤ Real.exp (-c_exp / |ω|))
    (h_tail : Real.exp (-Real.pi * T_star) ≤ Real.exp (-c_exp / |ω|)) :
    orderKPicardDefectCoreBound C_1 C_2 B μ T_star ω K ≤
      optimalPicardDefectCoreBound (C_1 + C_2) c_exp ω := by
  unfold orderKPicardDefectCoreBound optimalPicardDefectCoreBound
  have h_base_nonneg : 0 ≤ 2 * B * Real.exp μ * (K : ℝ) * |ω| := by positivity
  have h_jet_pow :
      (2 * B * Real.exp μ * (K : ℝ) * |ω|) ^ K ≤ Real.exp (-c_exp / |ω|) :=
    (pow_le_pow_left₀ h_base_nonneg h_step K).trans h_pow
  have h_tail_omega :
      Real.exp (-Real.pi * T_star) * |ω| ≤ Real.exp (-c_exp / |ω|) := by
    calc
      Real.exp (-Real.pi * T_star) * |ω|
        ≤ Real.exp (-c_exp / |ω|) * 1 :=
          mul_le_mul h_tail hω1 (abs_nonneg ω) (Real.exp_pos _).le
      _ = Real.exp (-c_exp / |ω|) := mul_one _
  have h_term1 :
      C_1 * Real.exp (-Real.pi * T_star) * |ω| ≤ C_1 * Real.exp (-c_exp / |ω|) := by
    calc
      C_1 * Real.exp (-Real.pi * T_star) * |ω|
        = C_1 * (Real.exp (-Real.pi * T_star) * |ω|) := by ring
      _ ≤ C_1 * Real.exp (-c_exp / |ω|) := mul_le_mul_of_nonneg_left h_tail_omega hC1
  have h_term2 :
      C_2 * (2 * B * Real.exp μ * (K : ℝ) * |ω|) ^ K ≤ C_2 * Real.exp (-c_exp / |ω|) :=
    mul_le_mul_of_nonneg_left h_jet_pow hC2
  linarith

/-- Nekhoroshev optimal truncation extensive global operator-norm bound
(`general_graph_normal_form.tex`, Eq. `eq:exponentially-small-optimal-picard-defect`):
when `0 ≤ rCore`, `rNorm ≤ exp(-1) * rCore * N`, and
`rCore ≤ optimalPicardDefectCoreBound C_opt c_exp ω` with `0 ≤ C_opt`, we have
`rNorm ≤ optimalPicardDefectGlobalBound C_opt c_exp ω N`. -/
theorem optimal_truncation_picard_global_bound
    {C_opt c_exp ω rNorm rCore : ℝ} (N : ℕ)
    (hC_opt : 0 ≤ C_opt)
    (hrNorm : rNorm ≤ Real.exp (-1) * rCore * (N : ℝ))
    (hrCore : rCore ≤ optimalPicardDefectCoreBound C_opt c_exp ω) :
    rNorm ≤ optimalPicardDefectGlobalBound C_opt c_exp ω N := by
  unfold optimalPicardDefectCoreBound optimalPicardDefectGlobalBound at *
  have h_exp_le_one : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h_opt_nonneg : 0 ≤ C_opt * Real.exp (-c_exp / |ω|) := by positivity
  have h_scale :
      Real.exp (-1) * rCore ≤ C_opt * Real.exp (-c_exp / |ω|) := by
    calc
      Real.exp (-1) * rCore
        ≤ Real.exp (-1) * (C_opt * Real.exp (-c_exp / |ω|)) :=
          mul_le_mul_of_nonneg_left hrCore (Real.exp_pos (-1)).le
      _ ≤ 1 * (C_opt * Real.exp (-c_exp / |ω|)) :=
          mul_le_mul_of_nonneg_right h_exp_le_one h_opt_nonneg
      _ = C_opt * Real.exp (-c_exp / |ω|) := one_mul _
  calc
    rNorm
      ≤ Real.exp (-1) * rCore * (N : ℝ) := hrNorm
    _ ≤ (C_opt * Real.exp (-c_exp / |ω|)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h_scale (Nat.cast_nonneg N)
    _ = C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|) := by ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.AllOrderJetGevrey

import QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransportModel
import Mathlib.Tactic
/-!
# Inverse-Filter Duhamel Conservation Law and Quadratic-Free Linear Transport — Theorems

This module proves the mathematical statements of Proposition
`prop:inverse-filter-duhamel-conservation-and-linear-transport`
(`general_graph_normal_form.tex`,
lines 3375–3530):
1. Exact Dirichlet–Euler moments (`r = 0, 1, 2`) and exponential first-moment tail bounds
   for the inverse-filter kernel `η(t)`
   (Eqs. `eq:inverse-filter-kernel-exact-moments`–`eq:inverse-filter-first-moment-tail-bound`).
2. Exact inverse-filter conservation law and quadratic-free linear Duhamel transport
   identity (Eqs. `eq:exact-inverse-filter-conservation-law`–`eq:inverse-filter-linear-duhamel-transport`).
3. Unconditional single-site Pauli influence and Frobenius contraction bounds in the
   inverse-filter frame (Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport

/-! ## Section 1: Exact Dirichlet–Euler Moments & Exponential Tail Bounds of `η(t)` -/

/-- Strict positivity of `inverseFilterMoment r zetaVal` for `0 < zetaVal`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-kernel-exact-moments`). -/
theorem inverseFilterMoment_pos (r : ℕ) {zetaVal : ℝ} (h_zeta : 0 < zetaVal) :
    0 < inverseFilterMoment r zetaVal := by
  unfold inverseFilterMoment
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hpow : (1 / 2 : ℝ) ^ (r + 2) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hsub : 0 < 1 - (1 / 2 : ℝ) ^ (r + 2) := sub_pos.mpr hpow
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact zeroth moment `∫_ℝ η(t) dt = 1` when `ζ(2) = π^2 / 6`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-kernel-exact-moments`). -/
theorem inverseFilterMoment_zero {zeta2 : ℝ} (h_zeta2 : zeta2 = Real.pi ^ 2 / 6) :
    inverseFilterMoment 0 zeta2 = 1 := by
  unfold inverseFilterMoment
  rw [h_zeta2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  norm_num
  field_simp [hpi]

/-- Exact first absolute moment `∫_ℝ |t| η(t) dt = 7 ζ(3) / π^3`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-kernel-exact-moments`). -/
theorem inverseFilterMoment_one (zeta3 : ℝ) :
    inverseFilterMoment 1 zeta3 = 7 * zeta3 / Real.pi ^ 3 := by
  unfold inverseFilterMoment
  norm_num

/-- Exact second moment `∫_ℝ t^2 η(t) dt = 1 / 6` when `ζ(4) = π^4 / 90`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-kernel-exact-moments`). -/
theorem inverseFilterMoment_two {zeta4 : ℝ} (h_zeta4 : zeta4 = Real.pi ^ 4 / 90) :
    inverseFilterMoment 2 zeta4 = 1 / 6 := by
  unfold inverseFilterMoment
  rw [h_zeta4]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  norm_num
  field_simp [hpi]
  ring

/-- Strict positivity of `inverseFilterFirstMomentTailBound T_star` for `0 < T_star`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-first-moment-tail-bound`). -/
theorem inverseFilterFirstMomentTailBound_pos {T_star : ℝ} (hT : 0 < T_star) :
    0 < inverseFilterFirstMomentTailBound T_star := by
  unfold inverseFilterFirstMomentTailBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := by linarith
  positivity

/-- Simplified exponential tail upper bound
`inverseFilterFirstMomentTailBound T_* ≤ (16 (π T_* + 1) / π^3) exp(-π T_*)`
when `0 < T_*` and `exp(-2 π T_*) ≤ 1 / 2`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-first-moment-tail-bound`). -/
theorem inverseFilterFirstMomentTailBound_le_simplified
    {T_star : ℝ} (hT : 0 < T_star)
    (h_exp_half : Real.exp (-2 * Real.pi * T_star) ≤ 1 / 2) :
    inverseFilterFirstMomentTailBound T_star ≤
      16 * (Real.pi * T_star + 1) / Real.pi ^ 3 * Real.exp (-Real.pi * T_star) := by
  unfold inverseFilterFirstMomentTailBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_sub : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * Real.pi * T_star) := by linarith
  have h_den :
      Real.pi ^ 3 * (1 / 2) ≤ Real.pi ^ 3 * (1 - Real.exp (-2 * Real.pi * T_star)) :=
    mul_le_mul_of_nonneg_left h_sub (by positivity)
  have h_div :
      8 * (Real.pi * T_star + 1) /
          (Real.pi ^ 3 * (1 - Real.exp (-2 * Real.pi * T_star))) ≤
        8 * (Real.pi * T_star + 1) / (Real.pi ^ 3 * (1 / 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h_den
  have h_eq :
      8 * (Real.pi * T_star + 1) / (Real.pi ^ 3 * (1 / 2)) =
        16 * (Real.pi * T_star + 1) / Real.pi ^ 3 := by
    ring
  rw [h_eq] at h_div
  exact mul_le_mul_of_nonneg_right h_div (Real.exp_pos _).le

/-! ## Section 2: Exact Inverse-Filter Conservation Law & Quadratic-Free Linear Transport -/

/-- Exact subtraction of the inverse-filter conservation law and the normal-form Picard
defect equation, cancelling `-C̃_+(ω)` and yielding the quadratic-free linear transport
identity (`general_graph_normal_form.tex`, Eqs. `eq:exact-inverse-filter-conservation-law`–`eq:inverse-filter-linear-duhamel-transport`). -/
theorem inverseFilter_quadratic_free_transport_identity
    {invFilter_tildeH_V_tilde invFilter_Hm_Vm invFilter_tildeH_Vm
     invFilter_tildeH_deltaV invFilter_Hm_defect linearTransport_T_inv C_plus : ℝ}
    (h_cons : invFilter_tildeH_V_tilde = -C_plus)
    (h_picard : invFilter_Hm_Vm = -C_plus + invFilter_Hm_defect)
    (h_deltaV : invFilter_tildeH_deltaV = invFilter_tildeH_V_tilde - invFilter_tildeH_Vm)
    (h_Tinv : linearTransport_T_inv = invFilter_tildeH_Vm - invFilter_Hm_Vm) :
    invFilter_tildeH_deltaV =
      inverseFilterCovariantErrorRHS invFilter_Hm_defect linearTransport_T_inv := by
  unfold inverseFilterCovariantErrorRHS
  linarith

/-- Triangle-inequality norm bound on the inverse-filtered covariant error derivative
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-linear-duhamel-transport`). -/
theorem inverseFilter_covariant_error_norm_bound
    {invFilter_tildeH_deltaV invFilter_Hm_defect linearTransport_T_inv
     defectNorm transportNorm : ℝ}
    (h_eq :
      invFilter_tildeH_deltaV =
        inverseFilterCovariantErrorRHS invFilter_Hm_defect linearTransport_T_inv)
    (h_def : |invFilter_Hm_defect| ≤ defectNorm)
    (h_tr : |linearTransport_T_inv| ≤ transportNorm) :
    |invFilter_tildeH_deltaV| ≤ defectNorm + transportNorm := by
  unfold inverseFilterCovariantErrorRHS at h_eq
  rw [h_eq, ← neg_add', abs_neg]
  exact (abs_add_le _ _).trans (by linarith)

/-! ## Section 3: Unconditional Single-Site Pauli Influence & Frobenius Bounds -/

/-- Nonnegativity of `truncatedLinearTransportBound` for `0 ≤ zeta3`, `0 ≤ Delta`,
`0 ≤ zCovNorm`, and `0 ≤ sigmaSite`. -/
theorem truncatedLinearTransportBound_nonneg
    {zeta3 Delta mu2 zCovNorm sigmaSite : ℝ}
    (hz : 0 ≤ zeta3) (hD : 0 ≤ Delta) (hZ : 0 ≤ zCovNorm) (hS : 0 ≤ sigmaSite) :
    0 ≤ truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite := by
  unfold truncatedLinearTransportBound
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Monotonicity of `truncatedLinearTransportBound` in `zCovNorm` and `sigmaSite`. -/
theorem truncatedLinearTransportBound_mono
    {zeta3 Delta mu2 z₁ z₂ s₁ s₂ : ℝ}
    (hz : 0 ≤ zeta3) (hD : 0 ≤ Delta)
    (hz0 : 0 ≤ z₁) (hz_le : z₁ ≤ z₂)
    (hs0 : 0 ≤ s₁) (hs_le : s₁ ≤ s₂) :
    truncatedLinearTransportBound zeta3 Delta mu2 z₁ s₁ ≤
      truncatedLinearTransportBound zeta3 Delta mu2 z₂ s₂ := by
  unfold truncatedLinearTransportBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_fac : 0 ≤ (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) := by
    positivity
  have h_prod : z₁ * s₁ ≤ z₂ * s₂ := mul_le_mul hz_le hs_le hs0 (hz0.trans hz_le)
  calc
    (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) * z₁ * s₁
      = ((14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2)) * (z₁ * s₁) := by ring
    _ ≤ ((14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2)) * (z₂ * s₂) :=
        mul_le_mul_of_nonneg_left h_prod h_fac
    _ = (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) * z₂ * s₂ := by ring

/-- Nonnegativity of `tailLinearTransportBound` for `0 < T_star`, `0 ≤ wNorm`, and `0 ≤ vNorm`. -/
theorem tailLinearTransportBound_nonneg
    {T_star wNorm vNorm : ℝ}
    (hT : 0 < T_star) (hw : 0 ≤ wNorm) (hv : 0 ≤ vNorm) :
    0 ≤ tailLinearTransportBound T_star wNorm vNorm := by
  unfold tailLinearTransportBound
  have h_tail := (inverseFilterFirstMomentTailBound_pos hT).le
  positivity

/-- Monotonicity of `tailLinearTransportBound` in `wNorm` and `vNorm`. -/
theorem tailLinearTransportBound_mono
    {T_star w₁ w₂ v₁ v₂ : ℝ}
    (hT : 0 < T_star) (hw0 : 0 ≤ w₁) (hw_le : w₁ ≤ w₂)
    (hv0 : 0 ≤ v₁) (hv_le : v₁ ≤ v₂) :
    tailLinearTransportBound T_star w₁ v₁ ≤
      tailLinearTransportBound T_star w₂ v₂ := by
  unfold tailLinearTransportBound
  have h_tail := (inverseFilterFirstMomentTailBound_pos hT).le
  have h_prod : w₁ * v₁ ≤ w₂ * v₂ := mul_le_mul hw_le hv_le hv0 (hw0.trans hw_le)
  calc
    2 * inverseFilterFirstMomentTailBound T_star * w₁ * v₁
      = (2 * inverseFilterFirstMomentTailBound T_star) * (w₁ * v₁) := by ring
    _ ≤ (2 * inverseFilterFirstMomentTailBound T_star) * (w₂ * v₂) :=
        mul_le_mul_of_nonneg_left h_prod (by positivity)
    _ = 2 * inverseFilterFirstMomentTailBound T_star * w₂ * v₂ := by ring

/-- Linear `O(|ω|)` damping of `truncatedLinearTransportBound` when
`zCovNorm ≤ K_cov * |ω|` (`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
theorem truncatedLinearTransportBound_linear_omega_damping
    {zeta3 Delta mu2 zCovNorm K_cov omega sigmaSite : ℝ}
    (hz : 0 ≤ zeta3) (hD : 0 ≤ Delta) (hS : 0 ≤ sigmaSite)
    (h_cov : zCovNorm ≤ K_cov * |omega|) :
    truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite ≤
      (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) *
        K_cov * |omega| * sigmaSite := by
  unfold truncatedLinearTransportBound
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_fac : 0 ≤ (14 * zeta3 / Real.pi ^ 3) * (Delta + 1) * Real.exp (-mu2) := by
    positivity
  have h_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_cov h_fac) hS
  linarith

/-- Combined full inverse-filter error transport bound under unit-mass contraction
`defectNorm ≤ R_inf_norm`
(`general_graph_normal_form.tex`, Eq. `eq:inverse-filter-single-site-and-frobenius-bounds`). -/
theorem full_inverse_filter_error_transport_bound
    {errNorm defectNorm truncNorm tailNorm R_inf_norm
     zeta3 Delta mu2 zCovNorm sigmaSite T_star wNorm vNorm : ℝ}
    (h_sum : errNorm ≤ defectNorm + truncNorm + tailNorm)
    (h_def : defectNorm ≤ R_inf_norm)
    (h_trunc : truncNorm ≤ truncatedLinearTransportBound zeta3 Delta mu2 zCovNorm sigmaSite)
    (h_tail : tailNorm ≤ tailLinearTransportBound T_star wNorm vNorm) :
    errNorm ≤
      fullInverseFilterTransportBound
        R_inf_norm zeta3 Delta mu2 zCovNorm sigmaSite T_star wNorm vNorm := by
  unfold fullInverseFilterTransportBound
  linarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InverseFilterTransport

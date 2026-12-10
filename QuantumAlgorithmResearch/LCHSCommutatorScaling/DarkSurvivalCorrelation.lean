import QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelationModel
import Mathlib.Tactic
/-!
# Global Bit-Flip Parity Diagonalization, Dark Survival Transfer, and Edge-Correlation Dressing — Theorems

This module proves the mathematical statements of Proposition
`prop:dark-survival-and-pauli-correlation-transfer`
(`general_graph_normal_form.tex`,
lines 2881–3067):
1. Global bit-flip parity block diagonalization and high-order geometric parity-splitting
   suppression (Eqs. `eq:global-bit-flip-parity-commutation` and
   `eq:schur-parity-splitting-geometric-bound`).
2. Peierls–Bogoliubov dark-state survival ordering and end-to-end survival probability
   transfer bounds (Eqs. `eq:peierls-bogoliubov-dark-survival-ordering` and
   `eq:end-to-end-dark-survival-transfer`).
3. First-order Duhamel bright-subspace leakage bound and two-point `Z_u Z_v` cut-edge
   frustration dressing bounds (Eqs. `eq:bright-leakage-duhamel-bound` and
   `eq:two-point-zz-cut-dressing-bound`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation

/-! ## Section 1: Global Bit-Flip Parity Diagonalization & Geometric Parity-Splitting Bound -/

/-- Vanishing of the odd-even dark-parity off-diagonal matrix element
`⟨ψ_+| A_{dark} |ψ_-⟩ = -⟨ψ_+| A_{dark} |ψ_-⟩ = 0`
(`general_graph_normal_form.tex`, lines 3008–3009). -/
theorem parityOffDiag_eq_zero {a_pm : ℝ} (h_symm : a_pm = -a_pm) :
    a_pm = 0 := by
  linarith

/-- Exact identity `(a00 + a01) - (a00 - a01) = 2 * a01` relating the parity eigenvalue
splitting `⟨ψ_+| A_{dark} |ψ_+⟩ - ⟨ψ_-| A_{dark} |ψ_-⟩` to `2 ⟨0^N| A_{dark} |1^N⟩`
(`general_graph_normal_form.tex`, Eq. `eq:schur-parity-splitting-geometric-bound`). -/
theorem parityEigenvalueDiff_eq_two_offDiag (a00 a01 : ℝ) :
    (a00 + a01) - (a00 - a01) = 2 * a01 := by
  ring

/-- Nonnegativity of `schurParitySplittingBound` for `0 < T`, `0 ≤ dStar`, `0 ≤ N`,
and `0 ≤ normWbb`
(`general_graph_normal_form.tex`, Eq. `eq:schur-parity-splitting-geometric-bound`). -/
theorem schurParitySplittingBound_nonneg
    {T dStar N ω normHdb normWbb : ℝ} (rStar : ℕ)
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    0 ≤ schurParitySplittingBound T dStar N ω normHdb normWbb rStar := by
  unfold schurParitySplittingBound
  have h_term : 0 ≤ (dStar / 4) * N * ω ^ 2 := by positivity
  have h_den : 0 < 2 * T + (dStar / 4) * N * ω ^ 2 := by linarith
  positivity

/-- Uniform `O(1 / T)` prefactor bound
`schurParitySplittingBound ≤ (normHdb ^ 2 / T) * (normWbb / (4 * T)) ^ rStar`
for `0 < T`, `0 ≤ dStar`, `0 ≤ N`, and `0 ≤ normWbb`. -/
theorem schurParitySplittingBound_le_inv_T
    {T dStar N ω normHdb normWbb : ℝ} (rStar : ℕ)
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    schurParitySplittingBound T dStar N ω normHdb normWbb rStar ≤
      (normHdb ^ 2 / T) * (normWbb / (4 * T)) ^ rStar := by
  unfold schurParitySplittingBound
  have h_term : 0 ≤ (dStar / 4) * N * ω ^ 2 := by positivity
  have h_den_le : 2 * T ≤ 2 * T + (dStar / 4) * N * ω ^ 2 := by linarith
  have h_div :
      2 * normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ≤
        2 * normHdb ^ 2 / (2 * T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h_den_le
  have h_cancel : 2 * normHdb ^ 2 / (2 * T) = normHdb ^ 2 / T := by
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp [hT_ne]
  rw [h_cancel] at h_div
  exact mul_le_mul_of_nonneg_right h_div (by positivity)

/-- Geometric decay `schurParitySplittingBound ≤ (normHdb ^ 2 / T) * (1 / 2) ^ rStar`
when `0 < T`, `0 ≤ dStar`, `0 ≤ N`, and `0 ≤ normWbb ≤ 2 * T`
(`general_graph_normal_form.tex`, Eq. `eq:schur-parity-splitting-geometric-bound`). -/
theorem schurParitySplittingBound_geometric_decay
    {T dStar N ω normHdb normWbb : ℝ} (rStar : ℕ)
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N)
    (hW0 : 0 ≤ normWbb) (hW_le : normWbb ≤ 2 * T) :
    schurParitySplittingBound T dStar N ω normHdb normWbb rStar ≤
      (normHdb ^ 2 / T) * (1 / 2 : ℝ) ^ rStar := by
  have h_base := schurParitySplittingBound_le_inv_T
    (dStar := dStar) (N := N) (ω := ω) (normHdb := normHdb) rStar hT hd hN hW0
  have h_ratio : normWbb / (4 * T) ≤ 1 / 2 := by
    have h_div : normWbb / (4 * T) ≤ (2 * T) / (4 * T) :=
      div_le_div_of_nonneg_right hW_le (by positivity)
    have h_half : (2 * T) / (4 * T) = 1 / 2 := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp [hT_ne]
      ring
    linarith
  have h_pow : (normWbb / (4 * T)) ^ rStar ≤ (1 / 2 : ℝ) ^ rStar :=
    pow_le_pow_left₀ (by positivity) h_ratio rStar
  exact h_base.trans (mul_le_mul_of_nonneg_left h_pow (by positivity))

/-! ## Section 2: Peierls–Bogoliubov Dark Survival Ordering & End-to-End Survival Transfer -/

/-- Peierls–Bogoliubov dark survival probability ordering
(`general_graph_normal_form.tex`, Eq. `eq:peierls-bogoliubov-dark-survival-ordering`):
when `(d_* / 4) N ω^2 ≤ λ_Schur ≤ λ_dd ≤ ‖H_{dd}‖` and
`exp(-λ_dd) ≤ τ_m ≤ exp(-(d_* / 4) N ω^2)`, we have
`exp(-‖H_{dd}‖) ≤ exp(-λ_dd) ≤ min(τ_m, exp(-λ_Schur)) ≤ max(τ_m, exp(-λ_Schur)) ≤ exp(-(d_* / 4) N ω^2)`. -/
theorem peierls_bogoliubov_dark_survival_ordering
    {dStar N ω lambda_Schur lambda_dd normHdd τ_m : ℝ}
    (h_schur_low : (dStar / 4) * N * ω ^ 2 ≤ lambda_Schur)
    (h_schur_dd : lambda_Schur ≤ lambda_dd)
    (h_dd_norm : lambda_dd ≤ normHdd)
    (h_jensen : Real.exp (-lambda_dd) ≤ τ_m)
    (h_tau_up : τ_m ≤ Real.exp (-(dStar / 4) * N * ω ^ 2)) :
    Real.exp (-normHdd) ≤ Real.exp (-lambda_dd) ∧
    Real.exp (-lambda_dd) ≤ min τ_m (Real.exp (-lambda_Schur)) ∧
    max τ_m (Real.exp (-lambda_Schur)) ≤ Real.exp (-(dStar / 4) * N * ω ^ 2) := by
  have h1 : Real.exp (-normHdd) ≤ Real.exp (-lambda_dd) :=
    Real.exp_le_exp.mpr (by linarith)
  have h_dd_schur : Real.exp (-lambda_dd) ≤ Real.exp (-lambda_Schur) :=
    Real.exp_le_exp.mpr (by linarith)
  have h_schur_up : Real.exp (-lambda_Schur) ≤ Real.exp (-(dStar / 4) * N * ω ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨h1, le_min h_jensen h_dd_schur, max_le h_tau_up h_schur_up⟩

/-- Nonnegativity of `endToEndSurvivalTransferDD` for `0 < T`, `0 < dStar`, `0 < N`,
`ω ≠ 0`, and `0 ≤ normDeltaH`. -/
theorem endToEndSurvivalTransferDD_nonneg
    {T dStar N ω normDeltaH normHdb : ℝ}
    (hT : 0 < T) (hd : 0 < dStar) (hN : 0 < N) (hω : ω ≠ 0) (hdH : 0 ≤ normDeltaH) :
    0 ≤ endToEndSurvivalTransferDD T dStar N ω normDeltaH normHdb := by
  unfold endToEndSurvivalTransferDD
  have h_om2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have h_gam : 0 < (dStar / 4) * N * ω ^ 2 := by positivity
  have h_exp_gam : Real.exp (-(dStar / 4) * N * ω ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have h_num1 : 0 ≤ 1 - Real.exp (-(dStar / 4) * N * ω ^ 2) := by linarith
  have h_exp_2T : -2 * T + 1 ≤ Real.exp (-2 * T) := Real.add_one_le_exp (-2 * T)
  have h_num2 : 0 ≤ 2 * T - 1 + Real.exp (-2 * T) := by linarith
  positivity

/-- Nonnegativity of `endToEndSurvivalTransferSchur` for `0 < dStar`, `0 < N`, `ω ≠ 0`,
and nonnegative norms. -/
theorem endToEndSurvivalTransferSchur_nonneg
    {T dStar N ω normDeltaH normHdb normHdd normDeltaS : ℝ}
    (hd : 0 < dStar) (hN : 0 < N) (hω : ω ≠ 0)
    (hdH : 0 ≤ normDeltaH) (hdd : 0 ≤ normHdd) (hdb : 0 ≤ normHdb) (hdS : 0 ≤ normDeltaS) :
    0 ≤ endToEndSurvivalTransferSchur T dStar N ω normDeltaH normHdb normHdd normDeltaS := by
  unfold endToEndSurvivalTransferSchur
  have h_om2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have h_gam : 0 < (dStar / 4) * N * ω ^ 2 := by positivity
  have h_exp_gam : Real.exp (-(dStar / 4) * N * ω ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have h_num1 : 0 ≤ 1 - Real.exp (-(dStar / 4) * N * ω ^ 2) := by linarith
  have h_sum : 0 ≤ 1 + normHdd + normHdb + normDeltaS := by linarith
  positivity

/-- End-to-end triangle inequality transfer bound for `|τ_exact - τ_dd|`
(`general_graph_normal_form.tex`, Eq. `eq:end-to-end-dark-survival-transfer`). -/
theorem endToEnd_dark_survival_transfer_dd
    {T dStar N ω normDeltaH normHdb τ_exact τ_m τ_dd : ℝ}
    (h_gen :
      |τ_exact - τ_m| ≤
        ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH)
    (h_dec :
      |τ_m - τ_dd| ≤
        ((2 * T - 1 + Real.exp (-2 * T)) / (4 * T ^ 2)) *
          Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2) :
    |τ_exact - τ_dd| ≤ endToEndSurvivalTransferDD T dStar N ω normDeltaH normHdb := by
  unfold endToEndSurvivalTransferDD
  have h_tri := abs_sub_le τ_exact τ_m τ_dd
  linarith

/-- End-to-end triangle inequality transfer bound for `|τ_exact - τ_Schur|`
(`general_graph_normal_form.tex`, Eq. `eq:end-to-end-dark-survival-transfer`). -/
theorem endToEnd_dark_survival_transfer_schur
    {T dStar N ω normDeltaH normHdb normHdd normDeltaS τ_exact τ_m τ_Schur : ℝ}
    (h_gen :
      |τ_exact - τ_m| ≤
        ((1 - Real.exp (-(dStar / 4) * N * ω ^ 2)) / ((dStar / 4) * N * ω ^ 2)) * normDeltaH)
    (h_schur :
      |τ_m - τ_Schur| ≤
        (normHdb ^ 2 / (2 * T + (dStar / 4) * N * ω ^ 2) ^ 2) *
          (1 + normHdd + normHdb + normDeltaS) *
          Real.exp (-(dStar / 4) * N * ω ^ 2)) :
    |τ_exact - τ_Schur| ≤
      endToEndSurvivalTransferSchur T dStar N ω normDeltaH normHdb normHdd normDeltaS := by
  unfold endToEndSurvivalTransferSchur
  have h_tri := abs_sub_le τ_exact τ_m τ_Schur
  linarith

/-! ## Section 3: Bright-Subspace Leakage & Two-Point `Z_u Z_v` Edge-Correlation Dressing -/

/-- Nonnegativity of `brightLeakageKernel T`. -/
theorem brightLeakageKernel_nonneg (T : ℝ) :
    0 ≤ brightLeakageKernel T :=
  sq_nonneg _

/-- Upper bound `brightLeakageKernel T ≤ 1 / (4 * T ^ 2)` for `0 < T`
(`general_graph_normal_form.tex`, Eq. `eq:bright-leakage-duhamel-bound`). -/
theorem brightLeakageKernel_le_inv_four_T_sq {T : ℝ} (hT : 0 < T) :
    brightLeakageKernel T ≤ 1 / (4 * T ^ 2) := by
  unfold brightLeakageKernel
  have h_exp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have h_exp_le : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_num0 : 0 ≤ 1 - Real.exp (-T) := by linarith
  have h_num1 : 1 - Real.exp (-T) ≤ 1 := by linarith
  have h_div_le : (1 - Real.exp (-T)) / (2 * T) ≤ 1 / (2 * T) :=
    div_le_div_of_nonneg_right h_num1 (by positivity)
  calc
    ((1 - Real.exp (-T)) / (2 * T)) ^ 2
      = ((1 - Real.exp (-T)) / (2 * T)) * ((1 - Real.exp (-T)) / (2 * T)) := sq _
    _ ≤ (1 / (2 * T)) * (1 / (2 * T)) :=
        mul_self_le_mul_self (by positivity) h_div_le
    _ = 1 / (4 * T ^ 2) := by ring

/-- Extensive bright-subspace leakage bound
`brightLeakageBound T dStar N ω normHdb ≤ (exp(-2 μ) C_core^2 / (2 T^2)) N exp(-(d_* / 4) N ω^2)`
when `0 < T` and `normHdb ^ 2 ≤ 2 * exp(-2 μ) * C_core ^ 2 * N`
(`general_graph_normal_form.tex`, Eq. `eq:bright-leakage-duhamel-bound`). -/
theorem brightLeakageBound_le_extensive
    {μ C_core T dStar N ω normHdb : ℝ}
    (hT : 0 < T)
    (h_hdb : normHdb ^ 2 ≤ 2 * Real.exp (-2 * μ) * C_core ^ 2 * N) :
    brightLeakageBound T dStar N ω normHdb ≤
      (Real.exp (-2 * μ) * C_core ^ 2 / (2 * T ^ 2)) * N *
        Real.exp (-(dStar / 4) * N * ω ^ 2) := by
  unfold brightLeakageBound
  have h_ker_le := brightLeakageKernel_le_inv_four_T_sq hT
  have h_prod :
      brightLeakageKernel T * normHdb ^ 2 ≤
        (1 / (4 * T ^ 2)) * (2 * Real.exp (-2 * μ) * C_core ^ 2 * N) :=
    mul_le_mul h_ker_le h_hdb (sq_nonneg normHdb) (by positivity)
  have h_simp :
      (1 / (4 * T ^ 2)) * (2 * Real.exp (-2 * μ) * C_core ^ 2 * N) =
        (Real.exp (-2 * μ) * C_core ^ 2 / (2 * T ^ 2)) * N := by
    ring
  rw [h_simp] at h_prod
  calc
    brightLeakageKernel T * Real.exp (-(dStar / 4) * N * ω ^ 2) * normHdb ^ 2
      = (brightLeakageKernel T * normHdb ^ 2) *
          Real.exp (-(dStar / 4) * N * ω ^ 2) := by ring
    _ ≤ ((Real.exp (-2 * μ) * C_core ^ 2 / (2 * T ^ 2)) * N) *
          Real.exp (-(dStar / 4) * N * ω ^ 2) :=
        mul_le_mul_of_nonneg_right h_prod (Real.exp_pos _).le

/-- Nonnegativity of `cutDressingCoeff` for `0 < T`, `0 ≤ dStar`, `0 ≤ N`, and `0 ≤ normWbb`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-zz-cut-dressing-bound`). -/
theorem cutDressingCoeff_nonneg
    {T dStar N ω normWbb : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    0 ≤ cutDressingCoeff T dStar N ω normWbb := by
  unfold cutDressingCoeff
  have h_exp : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_num1 : 0 ≤ 1 - Real.exp (-T) := by linarith
  have h_ker : 0 ≤ brightLeakageKernel T := brightLeakageKernel_nonneg T
  positivity

/-- Inverse-`T` power upper bound
`cutDressingCoeff T dStar N ω normWbb ≤ 1 / (4 * T ^ 2) + (normWbb + (dStar / 4) * N * ω ^ 2) / (8 * T ^ 3)`
for `0 < T`, `0 ≤ dStar`, `0 ≤ N`, and `0 ≤ normWbb`. -/
theorem cutDressingCoeff_le_inv_T_powers
    {T dStar N ω normWbb : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) :
    cutDressingCoeff T dStar N ω normWbb ≤
      1 / (4 * T ^ 2) + (normWbb + (dStar / 4) * N * ω ^ 2) / (8 * T ^ 3) := by
  unfold cutDressingCoeff
  have h_exp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have h_num1 : 1 - Real.exp (-T) ≤ 1 := by linarith
  have h_term1 : (1 - Real.exp (-T)) / (4 * T ^ 2) ≤ 1 / (4 * T ^ 2) :=
    div_le_div_of_nonneg_right h_num1 (by positivity)
  have h_ker_le := brightLeakageKernel_le_inv_four_T_sq hT
  have h_fac_nonneg : 0 ≤ (normWbb + (dStar / 4) * N * ω ^ 2) / (2 * T) := by positivity
  have h_term2 :
      ((normWbb + (dStar / 4) * N * ω ^ 2) / (2 * T)) * brightLeakageKernel T ≤
        (normWbb + (dStar / 4) * N * ω ^ 2) / (8 * T ^ 3) := by
    calc
      ((normWbb + (dStar / 4) * N * ω ^ 2) / (2 * T)) * brightLeakageKernel T
        ≤ ((normWbb + (dStar / 4) * N * ω ^ 2) / (2 * T)) * (1 / (4 * T ^ 2)) :=
          mul_le_mul_of_nonneg_left h_ker_le h_fac_nonneg
      _ = (normWbb + (dStar / 4) * N * ω ^ 2) / (8 * T ^ 3) := by ring
  linarith

/-- Nonnegativity of `normalizedCutDressingBound` for `0 < T`, `0 ≤ dStar`, `0 ≤ N`,
`0 ≤ normWbb`, and `0 < τ_m`
(`general_graph_normal_form.tex`, Eq. `eq:two-point-zz-cut-dressing-bound`). -/
theorem normalizedCutDressingBound_nonneg
    {T dStar N ω normWbb normHdb τ_m : ℝ}
    (hT : 0 < T) (hd : 0 ≤ dStar) (hN : 0 ≤ N) (hW : 0 ≤ normWbb) (hτ : 0 < τ_m) :
    0 ≤ normalizedCutDressingBound T dStar N ω normWbb normHdb τ_m := by
  unfold normalizedCutDressingBound
  have h_coeff := cutDressingCoeff_nonneg (ω := ω) hT hd hN hW
  positivity

end QuantumAlgorithmResearch.LCHSCommutatorScaling.DarkSurvivalCorrelation

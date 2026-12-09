import QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransferModel
/-!
# Truncated Normal-Form Semigroup Positivity, Contractive Duhamel Transfer, and Inverse Filter — Theorems

This module proves the mathematical statements of Proposition
`prop:normal-form-propagator-duhamel-transfer`
(`general_graph_normal_form.tex`,
lines 1474–1677):
1. Unconditional positivity and `N`-independent coercivity window for `H_{[m]}(ω)` and its
   contractive semigroup `e^{-u H_{[m]}(ω)}`
   (Eqs. `eq:truncated-normal-form-positivity-window` and
   `eq:truncated-normal-form-coercivity-and-semigroup`).
2. Contractive two-sided Duhamel propagator and survival transfer bounds
   (Eqs. `eq:two-sided-duhamel-operator` and `eq:contractive-duhamel-transfer-bound`).
3. Positivity and zero-peak properties of the Mittag-Leffler partial fractions and inverse-filter
   kernel `η(t)`, together with derivative-loss-free source defect bounds
   (Eqs. `eq:forward-coth-operator-and-inverse-filter`, `eq:inverse-filter-contraction-bounds`,
   and `eq:source-defect-picard-identity`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer

/-! ## Section 1: Unconditional Positivity & `N`-Independent Coercivity Window -/

/-- Nonnegativity of `truncatedCoercivityFloor d_star N ω = (d_* / 4) N ω^2` for `0 ≤ d_star`. -/
theorem truncatedCoercivityFloor_nonneg {d_star : ℝ} (N : ℕ) (ω : ℝ) (hd : 0 ≤ d_star) :
    0 ≤ truncatedCoercivityFloor d_star N ω := by
  unfold truncatedCoercivityFloor
  positivity

/-- On the `N`-independent window `M_tail * |ω| ≤ d_star / 4`, the truncated normal-form
lower bound satisfies
`truncatedCoercivityFloor d_star N ω + 2 * T * D_val ≤ truncatedNormalFormLower d_star M_tail N ω D_val T`
(`general_graph_normal_form.tex`, Eq. `eq:truncated-normal-form-coercivity-and-semigroup`). -/
theorem truncatedCoercivityFloor_add_laplacian_le
    {d_star M_tail ω D_val T : ℝ} (N : ℕ)
    (h_win : M_tail * |ω| ≤ d_star / 4) :
    truncatedCoercivityFloor d_star N ω + 2 * T * D_val ≤
      truncatedNormalFormLower d_star M_tail N ω D_val T := by
  unfold truncatedCoercivityFloor truncatedNormalFormLower
  have h_abs_cube : M_tail * |ω| ^ 3 = (M_tail * |ω|) * ω ^ 2 := by
    have h_pow : |ω| ^ 3 = |ω| * |ω| ^ 2 := by ring
    rw [h_pow, sq_abs]
    ring
  have h_cubic_le : M_tail * |ω| ^ 3 ≤ (d_star / 4) * ω ^ 2 := by
    rw [h_abs_cube]
    exact mul_le_mul_of_nonneg_right h_win (sq_nonneg ω)
  have h_diff : (d_star / 4) * ω ^ 2 ≤ (d_star / 2) * ω ^ 2 - M_tail * |ω| ^ 3 := by
    linarith
  have h_mul_N :
      (d_star / 4) * (N : ℝ) * ω ^ 2 ≤
        ((d_star / 2) * ω ^ 2 - M_tail * |ω| ^ 3) * (N : ℝ) := by
    calc
      (d_star / 4) * (N : ℝ) * ω ^ 2
        = ((d_star / 4) * ω ^ 2) * (N : ℝ) := by ring
      _ ≤ ((d_star / 2) * ω ^ 2 - M_tail * |ω| ^ 3) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h_diff (Nat.cast_nonneg N)
  linarith

/-- Coercivity floor and nonnegativity of `truncatedNormalFormLower` on `M_tail * |ω| ≤ d_star / 4`
for `0 ≤ d_star, 0 ≤ T, 0 ≤ D_val` (`general_graph_normal_form.tex`,
Eq. `eq:truncated-normal-form-coercivity-and-semigroup`). -/
theorem truncatedCoercivityFloor_le_lower
    {d_star M_tail ω D_val T : ℝ} (N : ℕ)
    (hd : 0 ≤ d_star) (hT : 0 ≤ T) (hD : 0 ≤ D_val)
    (h_win : M_tail * |ω| ≤ d_star / 4) :
    0 ≤ truncatedCoercivityFloor d_star N ω ∧
    truncatedCoercivityFloor d_star N ω ≤
      truncatedNormalFormLower d_star M_tail N ω D_val T := by
  have h_floor0 := truncatedCoercivityFloor_nonneg N ω hd
  have h_add := truncatedCoercivityFloor_add_laplacian_le (D_val := D_val) (T := T) N h_win
  have h_lap : 0 ≤ 2 * T * D_val := by positivity
  refine ⟨h_floor0, by linarith⟩

/-- Semigroup contraction bound `0 < truncatedSemigroupFactor u d_star N ω ≤ 1` for `0 ≤ u`
and `0 ≤ d_star` (`general_graph_normal_form.tex`, line 1519). -/
theorem truncatedSemigroupFactor_bounds
    {u d_star : ℝ} (N : ℕ) (ω : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d_star) :
    0 < truncatedSemigroupFactor u d_star N ω ∧
    truncatedSemigroupFactor u d_star N ω ≤ 1 := by
  unfold truncatedSemigroupFactor
  have h_floor := truncatedCoercivityFloor_nonneg N ω hd
  have h_nonpos : -u * truncatedCoercivityFloor d_star N ω ≤ 0 := by nlinarith
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr h_nonpos⟩

/-! ## Section 2: Contractive Two-Sided Duhamel Propagator Transfer -/

/-- Strict positivity of `duhamelDampingFactor γ` for all `0 ≤ γ`. -/
theorem duhamelDampingFactor_pos {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < duhamelDampingFactor γ := by
  unfold duhamelDampingFactor
  split_ifs with hγ0
  · norm_num
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hexp_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos (by linarith) hγ_pos

/-- Contraction bound `duhamelDampingFactor γ ≤ 1` for all `0 ≤ γ`
(`general_graph_normal_form.tex`, Eq. `eq:contractive-duhamel-transfer-bound`). -/
theorem duhamelDampingFactor_le_one {γ : ℝ} (hγ : 0 ≤ γ) :
    duhamelDampingFactor γ ≤ 1 := by
  unfold duhamelDampingFactor
  split_ifs with hγ0
  · exact le_rfl
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    rw [div_le_one hγ_pos]
    have h_exp := Real.add_one_le_exp (-γ)
    linarith

/-- Nonnegativity and contraction of `duhamelPropagatorDefectBound γ deltaH`:
for `0 ≤ γ` and `0 ≤ deltaH`,
`0 ≤ duhamelPropagatorDefectBound γ deltaH ≤ deltaH`
(`general_graph_normal_form.tex`, Eq. `eq:contractive-duhamel-transfer-bound`). -/
theorem duhamelPropagatorDefectBound_bounds {γ deltaH : ℝ}
    (hγ : 0 ≤ γ) (hdelta : 0 ≤ deltaH) :
    0 ≤ duhamelPropagatorDefectBound γ deltaH ∧
    duhamelPropagatorDefectBound γ deltaH ≤ deltaH := by
  unfold duhamelPropagatorDefectBound
  have h_pos := (duhamelDampingFactor_pos hγ).le
  have h_le := duhamelDampingFactor_le_one hγ
  refine ⟨mul_nonneg h_pos hdelta, ?_⟩
  calc
    duhamelDampingFactor γ * deltaH
      ≤ 1 * deltaH := mul_le_mul_of_nonneg_right h_le hdelta
    _ = deltaH := one_mul _

/-- Damped `1 / γ` upper bound: for `0 < γ` and `0 ≤ deltaH`,
`duhamelPropagatorDefectBound γ deltaH ≤ deltaH / γ`. -/
theorem duhamelPropagatorDefectBound_le_div {γ deltaH : ℝ}
    (hγ : 0 < γ) (hdelta : 0 ≤ deltaH) :
    duhamelPropagatorDefectBound γ deltaH ≤ deltaH / γ := by
  unfold duhamelPropagatorDefectBound duhamelDampingFactor
  rw [if_neg hγ.ne']
  have hexp_pos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have h_div : (1 - Real.exp (-γ)) / γ ≤ 1 / γ :=
    div_le_div_of_nonneg_right (by linarith) hγ.le
  calc
    (1 - Real.exp (-γ)) / γ * deltaH
      ≤ (1 / γ) * deltaH := mul_le_mul_of_nonneg_right h_div hdelta
    _ = deltaH / γ := by ring

/-! ## Section 3: Unit-Mass Inverse Filter `A_H^{-1}` & Source Defect Identity -/

/-- Strict positivity of each Mittag-Leffler partial-fraction term
`mittagLefflerTerm n x = 8 / (x^2 + ((2 n + 1) π)^2)` (`general_graph_normal_form.tex`, line 1645). -/
theorem mittagLefflerTerm_pos (n : ℕ) (x : ℝ) :
    0 < mittagLefflerTerm n x := by
  unfold mittagLefflerTerm
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Value of `mittagLefflerTerm n x` at `x = 0`:
`mittagLefflerTerm n 0 = 8 / ((2 n + 1) π)^2`. -/
theorem mittagLefflerTerm_zero (n : ℕ) :
    mittagLefflerTerm n 0 = 8 / ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 := by
  unfold mittagLefflerTerm
  ring

/-- Every Mittag-Leffler term attains its maximum at `x = 0`:
`mittagLefflerTerm n x ≤ mittagLefflerTerm n 0`. -/
theorem mittagLefflerTerm_le_zero (n : ℕ) (x : ℝ) :
    mittagLefflerTerm n x ≤ mittagLefflerTerm n 0 := by
  unfold mittagLefflerTerm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden0 : 0 < (0 : ℝ) ^ 2 + ((2 * (n : ℝ) + 1) * Real.pi) ^ 2 := by positivity
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  exact div_le_div_of_nonneg_left (by norm_num) hden0 (by linarith)

/-- For every `t ≠ 0`, the coth argument inside `η(t)` satisfies `1 < inverseFilterCothRatio t`. -/
theorem one_lt_inverseFilterCothRatio {t : ℝ} (ht : t ≠ 0) :
    1 < inverseFilterCothRatio t := by
  unfold inverseFilterCothRatio
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : 0 < |t| := abs_pos.mpr ht
  have hexp_pos : 0 < Real.exp (-Real.pi * |t|) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.pi * |t|) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [one_lt_div (by linarith)]
  linarith

/-- Strict positivity of the inverse-filter kernel `η(t) = inverseFilterKernelEta t` for `t ≠ 0`
(`general_graph_normal_form.tex`, Eq. `eq:forward-coth-operator-and-inverse-filter`). -/
theorem inverseFilterKernelEta_pos {t : ℝ} (ht : t ≠ 0) :
    0 < inverseFilterKernelEta t := by
  unfold inverseFilterKernelEta
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog : 0 < Real.log (inverseFilterCothRatio t) :=
    Real.log_pos (one_lt_inverseFilterCothRatio ht)
  positivity

/-- Derivative-loss-free order-`m` source defect transfer via unit-mass `A_H^{-1}`
(`general_graph_normal_form.tex`, Eq. `eq:source-defect-picard-identity`):
when `sourceDefectNorm ≤ invFilterMass * picardDefectNorm`, `invFilterMass = 1`, and
`picardDefectNorm ≤ C_m * N * |ω|^m`, we have
`sourceDefectNorm ≤ C_m * N * |ω|^m`. -/
theorem sourceDefect_order_m_bound
    {sourceDefectNorm invFilterMass picardDefectNorm C_m ω : ℝ} (N m : ℕ)
    (h_inv : sourceDefectNorm ≤ invFilterMass * picardDefectNorm)
    (h_mass : invFilterMass = 1)
    (h_picard : picardDefectNorm ≤ C_m * (N : ℝ) * |ω| ^ m) :
    sourceDefectNorm ≤ C_m * (N : ℝ) * |ω| ^ m := by
  rw [h_mass, one_mul] at h_inv
  exact h_inv.trans h_picard

/-- Derivative-loss-free Nekhoroshev-optimal source defect transfer via unit-mass `A_H^{-1}`
(`general_graph_normal_form.tex`, Eq. `eq:source-defect-picard-identity`):
when `sourceDefectNorm ≤ invFilterMass * picardDefectNorm`, `invFilterMass = 1`, and
`picardDefectNorm ≤ C_opt * N * exp(-c_exp / |ω|)`, we have
`sourceDefectNorm ≤ C_opt * N * exp(-c_exp / |ω|)`. -/
theorem sourceDefect_optimal_truncation_bound
    {sourceDefectNorm invFilterMass picardDefectNorm C_opt c_exp ω : ℝ} (N : ℕ)
    (h_inv : sourceDefectNorm ≤ invFilterMass * picardDefectNorm)
    (h_mass : invFilterMass = 1)
    (h_picard : picardDefectNorm ≤ C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|)) :
    sourceDefectNorm ≤ C_opt * (N : ℝ) * Real.exp (-c_exp / |ω|) := by
  rw [h_mass, one_mul] at h_inv
  exact h_inv.trans h_picard

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PropagatorDuhamelTransfer

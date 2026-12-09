import QuantumAlgorithmResearch.LCHSCommutatorScaling.HyperbolicFrontendModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindow
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TruncatedFilterLocality
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Three Phase Regimes, Hyperbolic Frontend Schedule, and `C¹`-Matched Kernel Tail Proofs

This module formalizes:
1. **The Three Phase Regimes of the Pauli Propagator** (Theorem `regime:phase-diagram` of
   `phase_regimes.tex`),
2. **The Hyperbolic Frontend Schedule and Truncation Error Bounds**
   (Lemmas `hyper:conditioning-bounds` and `hyper:tail-error` of
   `hyperbolic_frontend.tex`), and
3. **The `C¹`-Matched Kernel Tail `L¹` Second-Derivative Bound**
   (`general_graph_normal_form.tex`).

## Main Results
- `critical_hyperboloid_identity`, `critical_condition_sandwich`,
  `critical_subexponential_physical_norm_bound`: exact hyperboloid relation, polynomial conditioning
  sandwich `(1 + a t)² ≤ χ_t ≤ (1 + 2 a t)²`, and sub-exponential decay bound at `a = ω`.
- `hyperbolic_hyperboloid_identity`, `hyperbolic_radius_and_condition_sandwich`:
  exact hyperboloid relation, exponential singular-value/conditioning sandwich
  `e^{μ t} ≤ R_t ≤ (a / μ) e^{μ t}` and `e^{2 μ t} ≤ R_t² ≤ (a / μ)² e^{2 μ t}`, and gap rationalization
  `a - μ = ω² / (a + μ)` for `a > ω ≥ 0`.
- `exp_one_le_four`, `hyperbolic_schedule_radius_bounds`, `hyperbolic_tail_error_bound`:
  executable schedule bounds `e^v ≤ 4^m`, `R_t ≤ H 4^m ≤ R_h`, `N ≤ 3 p_h`, exponential series
  tail bound `(4 / 3) 4^m / 4^{k₀ - 4 m} ≤ 2^{-p_h}`, and total coefficient error bound
  `δ ≤ ε₀ / (8 R_h) < 1 / 8`.
- `c1MatchedSecondDerivL1_pos`, `c1MatchedSecondDerivL1_splitting_identity`,
  `c1MatchedSecondDerivL1_extensive_bound`: positivity, piecewise `L¹` splitting identity
  `2 T_* (|κ'(T_*)| / T_*) + 2 |κ'(T_*)| = 4 |κ'(T_*)|`, and extensive `O(N)` tail bound.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Three Phase Regimes of the Pauli Propagator (`regime:phase-diagram`) -/

/-- At criticality `a = ω`, the scalar coefficients `(1, a * t, a * t)` lie on the unit
hyperboloid `1² + (a * t)² - (a * t)² = 1` (`phase_regimes.tex`, lines 143–145). -/
theorem critical_hyperboloid_identity (a t : ℝ) :
    (1 : ℝ) ^ 2 + (a * t) ^ 2 - (a * t) ^ 2 = 1 ∧
    (let (γ₀, γ₁, γ₂) := criticalCoefficients a t
     γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1) := by
  unfold criticalCoefficients
  constructor <;> ring

/-- Critical-point radius and condition-factor sandwich (`phase_regimes.tex`,
Eq. `regime:critical-growth`): for `0 ≤ a` and `0 ≤ t`,
`1 + a * t ≤ criticalRadius a t ≤ 1 + 2 * a * t` and
`(1 + a * t)² ≤ criticalConditionFactor a t ≤ (1 + 2 * a * t)²`. -/
theorem critical_condition_sandwich {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (1 + a * t ≤ criticalRadius a t ∧ criticalRadius a t ≤ 1 + 2 * a * t) ∧
    ((1 + a * t) ^ 2 ≤ criticalConditionFactor a t ∧
      criticalConditionFactor a t ≤ (1 + 2 * a * t) ^ 2) := by
  have hat : 0 ≤ a * t := mul_nonneg ha ht
  have hlow : 1 + a * t ≤ criticalRadius a t := by
    unfold criticalRadius
    have h1 := one_add_abs_le_sharpGramRadius (a * t)
    rwa [abs_of_nonneg hat] at h1
  have hhigh : criticalRadius a t ≤ 1 + 2 * a * t := by
    unfold criticalRadius
    have h2 := sharpGramRadius_le_one_add_two_abs (a * t)
    rw [abs_of_nonneg hat] at h2
    linarith
  have h1_nonneg : 0 ≤ 1 + a * t := by positivity
  have hR_nonneg : 0 ≤ criticalRadius a t := le_trans h1_nonneg hlow
  have hsq_low : (1 + a * t) ^ 2 ≤ criticalConditionFactor a t := by
    unfold criticalConditionFactor sharpPointwiseFactor
    exact pow_le_pow_left₀ h1_nonneg hlow 2
  have hsq_high : criticalConditionFactor a t ≤ (1 + 2 * a * t) ^ 2 := by
    unfold criticalConditionFactor sharpPointwiseFactor
    exact pow_le_pow_left₀ hR_nonneg hhigh 2
  exact ⟨⟨hlow, hhigh⟩, ⟨hsq_low, hsq_high⟩⟩

/-- Sub-exponential physical operator-norm bound at criticality (`phase_regimes.tex`,
lines 199–204): for `0 < γ`, `γ < a`, and `0 ≤ t`,
`exp(-a * t) * criticalRadius a t ≤ (1 + 2 * a / (e * (a - γ))) * exp(-γ * t)`. -/
theorem critical_subexponential_physical_norm_bound {a γ t : ℝ}
    (hγ : 0 < γ) (hγa : γ < a) (ht : 0 ≤ t) :
    Real.exp (-a * t) * criticalRadius a t ≤
      (1 + 2 * a / (Real.exp 1 * (a - γ))) * Real.exp (-γ * t) := by
  have ha : 0 ≤ a := (hγ.trans hγa).le
  have hσ : 0 < a - γ := sub_pos.mpr hγa
  have hR : criticalRadius a t ≤ 1 + 2 * a * t :=
    (critical_condition_sandwich ha ht).1.2
  have hexp_split : Real.exp (-a * t) = Real.exp (-(a - γ) * t) * Real.exp (-γ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_le_one : Real.exp (-(a - γ) * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have htradeoff : t * Real.exp (-(a - γ) * t) ≤ 1 / (Real.exp 1 * (a - γ)) :=
    mul_exp_neg_mul_le hσ ht
  have h2a : 0 ≤ 2 * a := by positivity
  have hmul_tradeoff :
      (2 * a) * (t * Real.exp (-(a - γ) * t)) ≤
        (2 * a) * (1 / (Real.exp 1 * (a - γ))) :=
    mul_le_mul_of_nonneg_left htradeoff h2a
  calc
    Real.exp (-a * t) * criticalRadius a t
      ≤ Real.exp (-a * t) * (1 + 2 * a * t) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _)
    _ = (Real.exp (-(a - γ) * t) + (2 * a) * (t * Real.exp (-(a - γ) * t))) *
          Real.exp (-γ * t) := by
        rw [hexp_split]
        ring
    _ ≤ (1 + (2 * a) * (1 / (Real.exp 1 * (a - γ)))) * Real.exp (-γ * t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith
    _ = (1 + 2 * a / (Real.exp 1 * (a - γ))) * Real.exp (-γ * t) := by ring

/-- In the hyperbolic regime `a > ω ≥ 0` with `μ > 0` and `μ² = a² - ω²`, the scalar
coefficients `(cosh(μ t), ω * (sinh(μ t) / μ), a * (sinh(μ t) / μ))` lie on the unit
hyperboloid (`phase_regimes.tex`, lines 143–145). -/
theorem hyperbolic_hyperboloid_identity {a ω μ : ℝ} (t : ℝ)
    (hμ : 0 < μ) (hsq : μ ^ 2 = a ^ 2 - ω ^ 2) :
    (Real.cosh (μ * t)) ^ 2 + (ω * (Real.sinh (μ * t) / μ)) ^ 2 -
      (a * (Real.sinh (μ * t) / μ)) ^ 2 = 1 := by
  have hμ_ne : μ ≠ 0 := hμ.ne'
  calc
    (Real.cosh (μ * t)) ^ 2 + (ω * (Real.sinh (μ * t) / μ)) ^ 2 -
        (a * (Real.sinh (μ * t) / μ)) ^ 2
      = (Real.cosh (μ * t)) ^ 2 - (a ^ 2 - ω ^ 2) * (Real.sinh (μ * t) / μ) ^ 2 := by ring
    _ = (Real.cosh (μ * t)) ^ 2 - (Real.sinh (μ * t)) ^ 2 := by
      rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hμ_ne)]
    _ = 1 := Real.cosh_sq_sub_sinh_sq (μ * t)

/-- Hyperbolic singular-value radius, condition-factor sandwich, and gap rationalization
(`phase_regimes.tex`, Eqs. `regime:hyperbolic-bounds` and line 133):
for `0 ≤ ω`, `ω < a`, `0 < μ`, `μ² = a² - ω²`, and `0 ≤ t`,
let `R_t := sharpGramRadius (a * (sinh(μ t) / μ))`. Then:
1. `exp(μ t) ≤ R_t ≤ (a / μ) * exp(μ t)`,
2. `exp(2 μ t) ≤ R_t² ≤ (a / μ)² * exp(2 μ t)`,
3. `a - μ = ω² / (a + μ)`. -/
theorem hyperbolic_radius_and_condition_sandwich {a ω μ t : ℝ}
    (hω : 0 ≤ ω) (hωa : ω < a) (hμ : 0 < μ) (hsq : μ ^ 2 = a ^ 2 - ω ^ 2) (ht : 0 ≤ t) :
    let R_t := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sinh (μ * t) / μ))
    (Real.exp (μ * t) ≤ R_t ∧ R_t ≤ (a / μ) * Real.exp (μ * t)) ∧
    (Real.exp (2 * μ * t) ≤ R_t ^ 2 ∧ R_t ^ 2 ≤ (a / μ) ^ 2 * Real.exp (2 * μ * t)) ∧
    a - μ = ω ^ 2 / (a + μ) := by
  dsimp only
  have ha : 0 < a := lt_of_le_of_lt hω hωa
  have h_sum_pos : 0 < a + μ := add_pos ha hμ
  have h_diff_mul : (a - μ) * (a + μ) = ω ^ 2 := by linarith [hsq]
  have h_gap_rat : a - μ = ω ^ 2 / (a + μ) := by
    rw [eq_div_iff h_sum_pos.ne']
    exact h_diff_mul
  have hμ_le_a : μ ≤ a := by
    have hdiff_nonneg : 0 ≤ a - μ := by
      rw [h_gap_rat]
      positivity
    linarith
  let x := μ * t
  have hx : 0 ≤ x := mul_nonneg hμ.le ht
  have hsinh_nonneg : 0 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hcosh_sq : 1 + (Real.sinh x) ^ 2 = (Real.cosh x) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  let A := a / μ
  have hA_ge_one : 1 ≤ A := (one_le_div hμ).mpr hμ_le_a
  have hA_nonneg : 0 ≤ A := by positivity
  let d := a * (Real.sinh x / μ)
  have hd_eq : d = A * Real.sinh x := by
    dsimp [d, A]
    ring
  have hd_nonneg : 0 ≤ d := by
    rw [hd_eq]
    exact mul_nonneg hA_nonneg hsinh_nonneg
  have hsinh_le_d : Real.sinh x ≤ d := by
    rw [hd_eq]
    nlinarith
  have hsqrt_low : Real.cosh x ≤ Real.sqrt (1 + d ^ 2) := by
    rw [← Real.sqrt_sq hcosh_pos.le, ← hcosh_sq]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsqrt_high : Real.sqrt (1 + d ^ 2) ≤ A * Real.cosh x := by
    have hAcosh_nonneg : 0 ≤ A * Real.cosh x := mul_nonneg hA_nonneg hcosh_pos.le
    rw [← Real.sqrt_sq hAcosh_nonneg]
    apply Real.sqrt_le_sqrt
    calc
      1 + d ^ 2 = 1 + A ^ 2 * (Real.sinh x) ^ 2 := by rw [hd_eq, mul_pow]
      _ ≤ A ^ 2 * (1 + (Real.sinh x) ^ 2) := by nlinarith [sq_nonneg (Real.sinh x)]
      _ = A ^ 2 * (Real.cosh x) ^ 2 := by rw [hcosh_sq]
      _ = (A * Real.cosh x) ^ 2 := by ring
  have hexp_eq : Real.cosh x + Real.sinh x = Real.exp x := Real.cosh_add_sinh x
  have hR_low : Real.exp x ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
    unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
    rw [abs_of_nonneg hd_nonneg, ← hexp_eq]
    linarith
  have hR_high : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ≤ A * Real.exp x := by
    unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
    rw [abs_of_nonneg hd_nonneg, ← hexp_eq]
    linarith [hd_eq]
  have hexp2 : (Real.exp x) ^ 2 = Real.exp (2 * μ * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp [x]
    ring
  have hR2_low : Real.exp (2 * μ * t) ≤ (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d) ^ 2 := by
    rw [← hexp2]
    exact pow_le_pow_left₀ (Real.exp_nonneg x) hR_low 2
  have hR2_high : (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d) ^ 2 ≤ A ^ 2 * Real.exp (2 * μ * t) := by
    calc
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d) ^ 2 ≤ (A * Real.exp x) ^ 2 :=
        pow_le_pow_left₀ (le_trans (Real.exp_nonneg x) hR_low) hR_high 2
      _ = A ^ 2 * (Real.exp x) ^ 2 := mul_pow A (Real.exp x) 2
      _ = A ^ 2 * Real.exp (2 * μ * t) := by rw [hexp2]
  exact ⟨⟨hR_low, hR_high⟩, ⟨hR2_low, hR2_high⟩, h_gap_rat⟩

/-! ## Section 2: Hyperbolic Frontend Schedule & Truncation Error Bounds -/

/-- Elementary upper bound `Real.exp 1 ≤ 4` used in the binary power-of-four schedule
(`hyperbolic_frontend.tex`, line 88). -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hhalf (Real.exp_nonneg (1 / 2))
    linarith
  have hexp_one_split : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_nonneg (1 / 2)]

/-- Schedule radius and truncation degree bounds (`hyperbolic_frontend.tex`,
Lemma `hyper:conditioning-bounds`, Eqs. `hyper:radius-bounds` and `hyper:precision-growth`):
if `0 ≤ v ≤ m`, `1 ≤ H`, `exp v ≤ R_t ≤ H * exp v`, and `2 * m + 7 ≤ p_h`, then:
- `exp v ≤ 4^m`,
- `R_t ≤ H * 4^m ≤ hyperbolicScheduleRadius H m`, and
- `hyperbolicTruncationDegree m p_h ≤ 3 * p_h`. -/
theorem hyperbolic_schedule_radius_bounds {v H R_t : ℝ} {m p_h : ℕ}
    (_hv0 : 0 ≤ v) (hvm : v ≤ (m : ℝ)) (hH : 1 ≤ H)
    (hR : Real.exp v ≤ R_t ∧ R_t ≤ H * Real.exp v)
    (hph : 2 * m + 7 ≤ p_h) :
    Real.exp v ≤ (4 : ℝ) ^ m ∧
    R_t ≤ H * (4 : ℝ) ^ m ∧
    H * (4 : ℝ) ^ m ≤ hyperbolicScheduleRadius H m ∧
    R_t ≤ hyperbolicScheduleRadius H m ∧
    hyperbolicTruncationDegree m p_h ≤ 3 * p_h := by
  have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul]
    simp
  have hexp_v_le_4m : Real.exp v ≤ (4 : ℝ) ^ m := by
    calc
      Real.exp v ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hvm
      _ = (Real.exp 1) ^ m := hexp_m
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_four m
  have hH_nonneg : 0 ≤ H := by linarith
  have hRt_le_H4m : R_t ≤ H * (4 : ℝ) ^ m :=
    hR.2.trans (mul_le_mul_of_nonneg_left hexp_v_le_4m hH_nonneg)
  have hH4m_le_Rh : H * (4 : ℝ) ^ m ≤ hyperbolicScheduleRadius H m := by
    unfold hyperbolicScheduleRadius
    have h4m_nonneg : 0 ≤ (4 : ℝ) ^ m := by positivity
    nlinarith
  have hdeg : hyperbolicTruncationDegree m p_h ≤ 3 * p_h := by
    unfold hyperbolicTruncationDegree
    omega
  exact ⟨hexp_v_le_4m, hRt_le_H4m, hH4m_le_Rh, hRt_le_H4m.trans hH4m_le_Rh, hdeg⟩

/-- Hyperbolic truncation tail and total coefficient error bound (`hyperbolic_frontend.tex`,
Lemma `hyper:tail-error`, Eq. `hyper:delta`):
for `1 ≤ m` and `N = hyperbolicTruncationDegree m p_h`, let `k₀ := 2 * N + 2`. Then:
1. `4 * m ≤ k₀` and `k₀ - 4 * m = 2 * m + 2 * p_h + 2`,
2. `(4 / 3) * 4^m / 4^{k₀ - 4 m} ≤ 2^{-p_h}`, and
3. if `δ ≤ 2 * H * 2^{-p_h}`, `0 < ε₀ < 1`, `1 ≤ H`, and
   `16 * hyperbolicScheduleRadius H m * H / ε₀ ≤ 2^{p_h}`, then
   `δ ≤ ε₀ / (8 * hyperbolicScheduleRadius H m)` and
   `ε₀ / (8 * hyperbolicScheduleRadius H m) < 1 / 8`. -/
theorem hyperbolic_tail_error_bound {m p_h : ℕ} {H ε₀ δ : ℝ}
    (hm : 1 ≤ m) (hH : 1 ≤ H) (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    (hδ : δ ≤ 2 * H * (2 : ℝ)⁻¹ ^ p_h)
    (hprec : 16 * hyperbolicScheduleRadius H m * H / ε₀ ≤ (2 : ℝ) ^ p_h) :
    let N := hyperbolicTruncationDegree m p_h
    let k₀ := 2 * N + 2
    4 * m ≤ k₀ ∧
    k₀ - 4 * m = 2 * m + 2 * p_h + 2 ∧
    (4 / 3 : ℝ) * (4 : ℝ) ^ m / (4 : ℝ) ^ (k₀ - 4 * m) ≤ (2 : ℝ)⁻¹ ^ p_h ∧
    δ ≤ ε₀ / (8 * hyperbolicScheduleRadius H m) ∧
    ε₀ / (8 * hyperbolicScheduleRadius H m) < 1 / 8 := by
  dsimp only
  let N := hyperbolicTruncationDegree m p_h
  let k₀ := 2 * N + 2
  have hk0_ge : 4 * m ≤ k₀ := by
    dsimp [k₀, N, hyperbolicTruncationDegree]
    omega
  have hk0_sub : k₀ - 4 * m = 2 * m + 2 * p_h + 2 := by
    dsimp [k₀, N, hyperbolicTruncationDegree]
    omega
  have htail : (4 / 3 : ℝ) * (4 : ℝ) ^ m / (4 : ℝ) ^ (k₀ - 4 * m) ≤ (2 : ℝ)⁻¹ ^ p_h := by
    have hsplit : k₀ - 4 * m = 2 + m + (m + 2 * p_h) := by omega
    rw [hsplit, pow_add, pow_add, inv_pow, ← one_div]
    have hden_pos : 0 < (4 : ℝ) ^ 2 * (4 : ℝ) ^ m * (4 : ℝ) ^ (m + 2 * p_h) := by positivity
    have h2_pos : 0 < (2 : ℝ) ^ p_h := by positivity
    rw [div_le_div_iff₀ hden_pos h2_pos, one_mul]
    have h2_le_4 : (2 : ℝ) ^ p_h ≤ (4 : ℝ) ^ p_h :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) p_h
    have h4_le_4 : (4 : ℝ) ^ p_h ≤ (4 : ℝ) ^ (m + 2 * p_h) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_le : (2 : ℝ) ^ p_h ≤ (4 : ℝ) ^ (m + 2 * p_h) := h2_le_4.trans h4_le_4
    have h43_le : (4 / 3 : ℝ) ≤ (4 : ℝ) ^ 2 := by norm_num
    have h4m_nonneg : 0 ≤ (4 : ℝ) ^ m := by positivity
    calc
      (4 / 3 : ℝ) * (4 : ℝ) ^ m * (2 : ℝ) ^ p_h
        ≤ (4 : ℝ) ^ 2 * (4 : ℝ) ^ m * (2 : ℝ) ^ p_h := by
          apply mul_le_mul_of_nonneg_right _ h2_pos.le
          exact mul_le_mul_of_nonneg_right h43_le h4m_nonneg
      _ ≤ (4 : ℝ) ^ 2 * (4 : ℝ) ^ m * (4 : ℝ) ^ (m + 2 * p_h) := by
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  let R_h := hyperbolicScheduleRadius H m
  have h4m_ge_4 : (4 : ℝ) ≤ (4 : ℝ) ^ m := by
    calc
      (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hRh_ge_16 : 16 ≤ R_h := by
    dsimp [R_h]
    unfold hyperbolicScheduleRadius
    nlinarith
  have hRh_pos : 0 < R_h := by linarith
  have hδ_bound : δ ≤ ε₀ / (8 * R_h) := by
    have h2_pos : 0 < (2 : ℝ) ^ p_h := by positivity
    have h16 : 16 * R_h * H ≤ (2 : ℝ) ^ p_h * ε₀ := (div_le_iff₀ hε0).mp hprec
    have h2H : 2 * H * (2 : ℝ)⁻¹ ^ p_h ≤ ε₀ / (8 * R_h) := by
      rw [inv_pow, ← one_div, mul_one_div, div_le_div_iff₀ h2_pos (by positivity)]
      linarith
    exact hδ.trans h2H
  have h_lt_eighth : ε₀ / (8 * R_h) < 1 / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨hk0_ge, hk0_sub, htail, hδ_bound, h_lt_eighth⟩

/-! ## Section 3: `C¹`-Matched Kernel Tail `L¹` Second-Derivative Bound -/

/-- For `T_* > 0`, both the boundary slope magnitude `c1MatchedTailSlopeAbs T_star` and the
`L¹` second-derivative norm `c1MatchedSecondDerivL1 T_star` are strictly positive. -/
theorem c1MatchedSecondDerivL1_pos {T_star : ℝ} (hT : 0 < T_star) :
    0 < c1MatchedTailSlopeAbs T_star ∧
    0 < c1MatchedSecondDerivL1 T_star := by
  have hexp_lt : Real.exp (-2 * Real.pi * T_star) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith [Real.pi_pos]
  have hsub : 0 < 1 - Real.exp (-2 * Real.pi * T_star) := sub_pos.mpr hexp_lt
  have hslope : 0 < c1MatchedTailSlopeAbs T_star := by
    unfold c1MatchedTailSlopeAbs
    positivity
  refine ⟨hslope, ?_⟩
  unfold c1MatchedSecondDerivL1
  positivity

/-- Piecewise `L¹` integration identity for `κ''_{tail, T_*}`:
integrating the constant second derivative `-|κ'(T_*)| / T_*` on `[-T_*, T_*]` contributes
`2 * T_* * (|κ'(T_*)| / T_*) = 2 |κ'(T_*)|`, and the two monotone tails `|t| > T_*` contribute
`2 |κ'(T_*)|`, giving `4 |κ'(T_*)| = c1MatchedSecondDerivL1 T_star`. -/
theorem c1MatchedSecondDerivL1_splitting_identity {T_star : ℝ} (hT : 0 < T_star) :
    2 * T_star * (c1MatchedTailSlopeAbs T_star / T_star) +
      2 * c1MatchedTailSlopeAbs T_star =
        c1MatchedSecondDerivL1 T_star := by
  unfold c1MatchedSecondDerivL1
  have hTne : T_star ≠ 0 := hT.ne'
  field_simp [hTne]
  ring

/-- Extensive `O(N)` bound for the `C¹`-matched kernel tail second-derivative factor:
when `0 < T_star` and `normX ≤ exp(-1) * C * N`, the product
`c1MatchedSecondDerivL1 T_star * normX` is bounded by
`(4 * exp(-1) * exp(-2 π T_*) / (1 - exp(-2 π T_*))) * C * N`. -/
theorem c1MatchedSecondDerivL1_extensive_bound {T_star normX C N : ℝ}
    (hT : 0 < T_star) (hX : normX ≤ Real.exp (-1) * C * N) :
    c1MatchedSecondDerivL1 T_star * normX ≤
      (4 * Real.exp (-1) * Real.exp (-2 * Real.pi * T_star) /
        (1 - Real.exp (-2 * Real.pi * T_star))) * C * N := by
  have hpos := (c1MatchedSecondDerivL1_pos hT).2.le
  calc
    c1MatchedSecondDerivL1 T_star * normX
      ≤ c1MatchedSecondDerivL1 T_star * (Real.exp (-1) * C * N) :=
        mul_le_mul_of_nonneg_left hX hpos
    _ = (4 * Real.exp (-1) * Real.exp (-2 * Real.pi * T_star) /
          (1 - Real.exp (-2 * Real.pi * T_star))) * C * N := by
        unfold c1MatchedSecondDerivL1 c1MatchedTailSlopeAbs
        ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling

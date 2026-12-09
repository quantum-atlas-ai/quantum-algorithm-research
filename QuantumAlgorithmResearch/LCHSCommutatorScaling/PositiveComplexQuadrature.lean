import QuantumAlgorithmResearch.LCHSCommutatorScaling.PositiveComplexQuadratureModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Positive Quadrature Sharp Radius, Rational Cauchy Rule, and Complex Tapered Grid

This module formalizes the core propositions, lemmas, and theorems from
`positive_quadrature.tex`
and
`complex_quadrature.tex`:
1. Proposition `prop:radius` (`positiveQuadratureSharpRadius`)
2. Proposition `prop:highmoments` (`higherAbsoluteMomentsLowerBound`)
3. Theorem `thm:rational-rule` and randomized Grover source-reflection amplification
   (`rationalCauchyRule_and_amplification`)
4. Lemma `lem:taper` and Lemma `lem:strip-trapezoid` (`complexTaperAndStripTrapezoidBounds`)
5. Theorem `thm:complex-grid` (`complexCauchyTaperedGrid_error_and_mass`)
6. Subsection `2.2` joint kernel, grid, and MPF schedule (`jointComplexGridMPFSchedule_bounds`)
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Positive Quadrature Sharp Radius (`positive_quadrature.tex`, Proposition `prop:radius`) -/

/-- Trigonometric doubling lower bound `2 (1 - cos(kt)) (1 + cos(kt)) ≥ 3 (1 - cos(kt))` when
`1 / 2 ≤ cos(kt) ≤ 1` (`positive_quadrature.tex`, Proposition `prop:radius`, line 24). -/
theorem trigDoublingExpr_ge_three_mul
    {cos_kt : ℝ} (h_half : 1 / 2 ≤ cos_kt) (h_one : cos_kt ≤ 1) :
    3 * (1 - cos_kt) ≤ trigDoublingExpr cos_kt := by
  unfold trigDoublingExpr
  nlinarith

/-- Step-size bound `t ≤ 4 E ≤ 1 / 8 < 1 / 2` when `0 < E ≤ 1 / 32`
(`positive_quadrature.tex`, Proposition `prop:radius`, line 33). -/
theorem sharpRadius_step_lt_half
    {t E : ℝ} (ht_le : t ≤ 4 * E) (hE1 : E ≤ 1 / 32) :
    t ≤ 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 2 ∧ t < 1 / 2 := by
  refine ⟨by linarith, by norm_num, by linarith⟩

/-- **Main Theorem 1 (Proposition `prop:radius`)**:
Trigonometric doubling inequality `2 (1 - cos(kt)) (1 + cos(kt)) ≥ 3 (1 - cos(kt))`,
step threshold `t = π / (3 R) ≤ 1 / 8 < 1 / 2`, and sharp radius lower bound
`R ≥ π / (12 E) > 0` for `0 < E ≤ 1 / 32` (`positive_quadrature.tex`, lines 9–37). -/
theorem positiveQuadratureSharpRadius
    {cos_kt R pi_val t E : ℝ}
    (h_half : 1 / 2 ≤ cos_kt) (h_one : cos_kt ≤ 1)
    (hR : 0 < R) (hpi : 0 < pi_val)
    (ht_eq : t = pi_val / (3 * R)) (ht_le : t ≤ 4 * E)
    (hE0 : 0 < E) (hE1 : E ≤ 1 / 32) :
    3 * (1 - cos_kt) ≤ trigDoublingExpr cos_kt ∧
      (t ≤ 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 2 ∧ t < 1 / 2) ∧
      (0 < sharpRadiusLowerBound pi_val E ∧ sharpRadiusLowerBound pi_val E ≤ R) := by
  have h_trig := trigDoublingExpr_ge_three_mul h_half h_one
  have h_step := sharpRadius_step_lt_half ht_le hE1
  unfold sharpRadiusLowerBound
  have h_rad_pos : 0 < pi_val / (12 * E) := by positivity
  have h_pi_le : pi_val ≤ R * (12 * E) := by
    have h_div : pi_val / (3 * R) ≤ 4 * E := ht_eq ▸ ht_le
    have h_mul := (div_le_iff₀ (by positivity : 0 < 3 * R)).mp h_div
    linarith
  have h_rad_le : pi_val / (12 * E) ≤ R :=
    (div_le_iff₀ (by positivity : 0 < 12 * E)).mpr h_pi_le
  exact ⟨h_trig, h_step, ⟨h_rad_pos, h_rad_le⟩⟩

/-! ## Section 2: Higher Absolute Moments (`positive_quadrature.tex`, Proposition `prop:highmoments`) -/

/-- Base-case evaluation `d_1 = 1` and `β_1 = 1 / 16` in Proposition `prop:highmoments`
(`positive_quadrature.tex`, lines 42–44). -/
theorem momentConstantD_one_and_beta_one :
    momentConstantD 1 = 1 ∧ momentConstantBeta 1 = 1 / 16 := by
  unfold momentConstantBeta momentConstantD
  norm_num

/-- Strict positivity `0 < d_p` for all `p ≥ 1` (`positive_quadrature.tex`, line 42). -/
theorem momentConstantD_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < momentConstantD p := by
  unfold momentConstantD
  have h_le : p - 1 ≤ 2 * p - 2 := by omega
  have h_choose_pos : 0 < Nat.choose (2 * p - 2) (p - 1) := Nat.choose_pos h_le
  have h_choose_real : 0 < (Nat.choose (2 * p - 2) (p - 1) : ℝ) := Nat.cast_pos.mpr h_choose_pos
  positivity

/-- Strict positivity `0 < β_p` for all `p ≥ 1` (`positive_quadrature.tex`, lines 43–44). -/
theorem momentConstantBeta_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < momentConstantBeta p := by
  unfold momentConstantBeta
  have hd : 0 < momentConstantD p := momentConstantD_pos hp
  positivity

/-- **Main Theorem 2 (Proposition `prop:highmoments`)**:
For `p ≥ 1` and `0 < E ≤ d_p² / (p 2^(2p + 1))`, with `x = 2^(p + 2) E / d_p`:
1. `d_1 = 1` and `β_1 = 1 / 16`,
2. `0 < d_p` and `0 < β_p`,
3. `0 < x ≤ d_p / (p 2^(p - 1))`,
4. Taylor remainder lower bound `d_p x / 2 ≤ d_p x - (1 / 2) (p 2^(p - 1)) x²`,
5. Approximation margin `d_p x / 2 - 2^p E = d_p x / 4 > 0`,
6. Moment lower bound `β_p E^(-(2p - 1)) > 0` (`positive_quadrature.tex`, lines 39–89). -/
theorem higherAbsoluteMomentsLowerBound
    {p : ℕ} {E : ℝ}
    (hp : 1 ≤ p)
    (hE0 : 0 < E)
    (hE_ub : E ≤ (momentConstantD p) ^ 2 / ((p : ℝ) * (2 : ℝ) ^ (2 * p + 1))) :
    (momentConstantD 1 = 1 ∧ momentConstantBeta 1 = 1 / 16) ∧
      (0 < momentConstantD p ∧ 0 < momentConstantBeta p) ∧
      (0 < momentTestPoint p E ∧
        momentTestPoint p E ≤ momentConstantD p / ((p : ℝ) * (2 : ℝ) ^ (p - 1))) ∧
      momentConstantD p * momentTestPoint p E / 2 ≤
        momentTaylorLower p (momentTestPoint p E) ∧
      (momentConstantD p * momentTestPoint p E / 2 - (2 : ℝ) ^ p * E =
          momentConstantD p * momentTestPoint p E / 4 ∧
        0 < momentConstantD p * momentTestPoint p E / 4) ∧
      0 < momentConstantBeta p / E ^ (2 * p - 1) := by
  have h_base := momentConstantD_one_and_beta_one
  have hd : 0 < momentConstantD p := momentConstantD_pos hp
  have hbeta : 0 < momentConstantBeta p := momentConstantBeta_pos hp
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < momentTestPoint p E := by
    unfold momentTestPoint
    positivity
  have h_pow_split : (2 : ℝ) ^ (2 * p + 1) = (2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p - 1) := by
    rw [show 2 * p + 1 = (p + 2) + (p - 1) by omega, pow_add]
  have h_denom1 : 0 < (p : ℝ) * (2 : ℝ) ^ (2 * p + 1) := by positivity
  have h_E_cleared : E * ((p : ℝ) * (2 : ℝ) ^ (2 * p + 1)) ≤ (momentConstantD p) ^ 2 :=
    (le_div_iff₀ h_denom1).mp hE_ub
  rw [h_pow_split] at h_E_cleared
  have h_denom2 : 0 < (p : ℝ) * (2 : ℝ) ^ (p - 1) := by positivity
  have hx_ub : momentTestPoint p E ≤ momentConstantD p / ((p : ℝ) * (2 : ℝ) ^ (p - 1)) := by
    unfold momentTestPoint
    rw [div_le_div_iff₀ hd h_denom2]
    have h_lhs_eq :
        (2 : ℝ) ^ (p + 2) * E * ((p : ℝ) * (2 : ℝ) ^ (p - 1)) =
          E * ((p : ℝ) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p - 1))) := by ring
    have h_rhs_eq : momentConstantD p * momentConstantD p = (momentConstantD p) ^ 2 := by ring
    linarith
  have h_taylor :
      momentConstantD p * momentTestPoint p E / 2 ≤
        momentTaylorLower p (momentTestPoint p E) := by
    unfold momentTaylorLower
    have hx_mul : momentTestPoint p E * ((p : ℝ) * (2 : ℝ) ^ (p - 1)) ≤ momentConstantD p :=
      (le_div_iff₀ h_denom2).mp hx_ub
    have h_quad :
        ((1 / 2 : ℝ) * momentTestPoint p E) *
          (momentTestPoint p E * ((p : ℝ) * (2 : ℝ) ^ (p - 1))) ≤
          ((1 / 2 : ℝ) * momentTestPoint p E) * momentConstantD p :=
      mul_le_mul_of_nonneg_left hx_mul (by positivity)
    linarith [show (1 / 2 : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (p - 1)) * (momentTestPoint p E) ^ 2 =
        ((1 / 2 : ℝ) * momentTestPoint p E) *
          (momentTestPoint p E * ((p : ℝ) * (2 : ℝ) ^ (p - 1))) by ring]
  have h_dx_eq : momentConstantD p * momentTestPoint p E = 4 * (2 : ℝ) ^ p * E := by
    unfold momentTestPoint
    have hd_ne : momentConstantD p ≠ 0 := ne_of_gt hd
    calc
      momentConstantD p * ((2 : ℝ) ^ (p + 2) * E / momentConstantD p)
        = (2 : ℝ) ^ (p + 2) * E * (momentConstantD p / momentConstantD p) := by ring
      _ = (2 : ℝ) ^ (p + 2) * E * 1 := by rw [div_self hd_ne]
      _ = 4 * (2 : ℝ) ^ p * E := by rw [pow_add]; ring
  have h_margin_eq :
      momentConstantD p * momentTestPoint p E / 2 - (2 : ℝ) ^ p * E =
        momentConstantD p * momentTestPoint p E / 4 := by
    linarith
  have h_margin_pos : 0 < momentConstantD p * momentTestPoint p E / 4 := by
    positivity
  have h_moment_pos : 0 < momentConstantBeta p / E ^ (2 * p - 1) := by
    positivity
  exact ⟨h_base, ⟨hd, hbeta⟩, ⟨hx_pos, hx_ub⟩, h_taylor, ⟨h_margin_eq, h_margin_pos⟩, h_moment_pos⟩

/-! ## Section 3: Rational Cauchy Rule & Source-Reflection Amplification (`positive_quadrature.tex`) -/

/-- Unnormalized midpoint-plus-tail operator error bound `(h / 2) (2 + π ν) + 2 / K ≤ (3 + π / 2) / K < 5 / K`
in Theorem `thm:rational-rule` (`positive_quadrature.tex`, lines 163–165). -/
theorem cauchyUnnormalizedError_le_and_lt
    {h pi_val nu K D B : ℝ}
    (hK : 0 < K) (hD1 : 1 ≤ D) (hnuD : nu ≤ D)
    (hB : B = K * D) (hh : h = 1 / B)
    (hpi0 : 0 < pi_val) (hpi4 : pi_val < 4) :
    cauchyUnnormalizedError h pi_val nu K ≤ (3 + pi_val / 2) / K ∧
      (3 + pi_val / 2) / K < 5 / K ∧
      cauchyUnnormalizedError h pi_val nu K < 5 / K := by
  unfold cauchyUnnormalizedError
  have hD_pos : 0 < D := by linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have h_num_le : 2 + pi_val * nu ≤ (2 + pi_val) * D := by
    nlinarith
  have h_cell_le : (h / 2) * (2 + pi_val * nu) ≤ (1 + pi_val / 2) / K := by
    rw [hh, hB]
    have h_factor : 1 / (K * D) / 2 = (1 / (2 * K * D)) := by ring
    rw [h_factor]
    have h_mul := mul_le_mul_of_nonneg_left h_num_le (by positivity : 0 ≤ 1 / (2 * K * D))
    have h_rhs : (1 / (2 * K * D)) * ((2 + pi_val) * D) = (1 + pi_val / 2) / K := by
      calc
        (1 / (2 * K * D)) * ((2 + pi_val) * D)
          = ((1 + pi_val / 2) / K) * (D / D) := by ring
        _ = ((1 + pi_val / 2) / K) * 1 := by rw [div_self hD_ne]
        _ = (1 + pi_val / 2) / K := mul_one _
    linarith
  have h_sum_le : (h / 2) * (2 + pi_val * nu) + 2 / K ≤ (3 + pi_val / 2) / K := by
    have h_add : (1 + pi_val / 2) / K + 2 / K = (3 + pi_val / 2) / K := by ring
    linarith
  have h_lt_five : (3 + pi_val / 2) / K < 5 / K :=
    div_lt_div_of_pos_right (by linarith) hK
  exact ⟨h_sum_le, h_lt_five, lt_of_le_of_lt h_sum_le h_lt_five⟩

/-- Nonnegativity and ordering `0 ≤ (K^(q - 1) - 1) / (4 (q - 1)) ≤ 2 K^(q - 1)` of the rational
Cauchy moment bounds for `q ≥ 2` and `K ≥ 1` (`positive_quadrature.tex`, Eq. `eq:cauchy-moments`). -/
theorem cauchyMomentBounds_nonneg_and_le
    {K : ℝ} {q : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) :
    0 ≤ cauchyMomentLowerBound K q ∧
      cauchyMomentLowerBound K q ≤ cauchyMomentUpperBound K q := by
  unfold cauchyMomentLowerBound cauchyMomentUpperBound
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_sub : 1 ≤ (q : ℝ) - 1 := by linarith
  have h_denom : 0 < 4 * ((q : ℝ) - 1) := by positivity
  have hK_pow : 1 ≤ K ^ (q - 1) := one_le_pow₀ hK
  have h_nonneg : 0 ≤ (K ^ (q - 1) - 1) / (4 * ((q : ℝ) - 1)) :=
    div_nonneg (by linarith) (le_of_lt h_denom)
  have h_le : (K ^ (q - 1) - 1) / (4 * ((q : ℝ) - 1)) ≤ 2 * K ^ (q - 1) := by
    rw [div_le_iff₀ h_denom]
    nlinarith
  exact ⟨h_nonneg, h_le⟩

/-- Randomized Grover source-reflection lower bound `1 / 2 - 1 / (4 M sin(2 ϑ)) ≥ 15 / 32 > 1 / 4`
and 50/50 mixture success probability `> 1 / 8` when `M ≥ 8 / τ_0` and `sin(2 ϑ) ≥ τ_0 > 0`
(`positive_quadrature.tex`, lines 300–309). -/
theorem groverRandomTrialLower_gt_quarter
    {τ_0 M sin2theta : ℝ}
    (hτ : 0 < τ_0) (hM : 8 / τ_0 ≤ M) (hsin : τ_0 ≤ sin2theta) :
    32 ≤ 4 * M * sin2theta ∧
      15 / 32 ≤ groverRandomTrialLower M sin2theta ∧
      (1 / 4 : ℝ) < 15 / 32 ∧
      (1 / 4 : ℝ) < groverRandomTrialLower M sin2theta ∧
      (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower M sin2theta := by
  unfold groverRandomTrialLower
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM_tau : 8 ≤ M * τ_0 := (div_le_iff₀ hτ).mp hM
  have hM_sin : M * τ_0 ≤ M * sin2theta := mul_le_mul_of_nonneg_left hsin (le_of_lt hM_pos)
  have h32 : 32 ≤ 4 * M * sin2theta := by linarith
  have h_inv : 1 / (4 * M * sin2theta) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) h32
  refine ⟨h32, by linarith, by norm_num, by linarith, by linarith⟩

/-- **Main Theorem 3 (Theorem `thm:rational-rule` & Randomized Source-Reflection Amplification)**:
Combines the unnormalized midpoint-plus-tail Cauchy error bound `< 5 / K`, normalized operator
error bound `10 / K ≤ η`, Cauchy moment bounds `0 ≤ (K^(q - 1) - 1) / (4 (q - 1)) ≤ 2 K^(q - 1)`,
and randomized Grover source-reflection trial success bound `> 1 / 8`
(`positive_quadrature.tex`, lines 132–181 and 298–309). -/
theorem rationalCauchyRule_and_amplification
    {η h pi_val nu K D B τ_0 M sin2theta : ℝ} {q : ℕ}
    (hη0 : 0 < η) (hK_eta : 10 / η ≤ K)
    (hD1 : 1 ≤ D) (hnuD : nu ≤ D)
    (hB : B = K * D) (hh : h = 1 / B)
    (hpi0 : 0 < pi_val) (hpi4 : pi_val < 4)
    (hq : 2 ≤ q) (hK1 : 1 ≤ K)
    (hτ : 0 < τ_0) (hM : 8 / τ_0 ≤ M) (hsin : τ_0 ≤ sin2theta) :
    (cauchyUnnormalizedError h pi_val nu K ≤ (3 + pi_val / 2) / K ∧
      (3 + pi_val / 2) / K < 5 / K ∧
      cauchyUnnormalizedError h pi_val nu K < 5 / K ∧
      10 / K ≤ η) ∧
      (0 ≤ cauchyMomentLowerBound K q ∧
        cauchyMomentLowerBound K q ≤ cauchyMomentUpperBound K q) ∧
      (15 / 32 ≤ groverRandomTrialLower M sin2theta ∧
        (1 / 4 : ℝ) < groverRandomTrialLower M sin2theta ∧
        (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower M sin2theta) := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_eta
  have h_unnorm := cauchyUnnormalizedError_le_and_lt hK_pos hD1 hnuD hB hh hpi0 hpi4
  have h_norm : 10 / K ≤ η := by
    have h_mul : 10 ≤ K * η := (div_le_iff₀ hη0).mp hK_eta
    exact (div_le_iff₀ hK_pos).mpr (by linarith)
  have h_mom := cauchyMomentBounds_nonneg_and_le hq hK1
  have h_grov := groverRandomTrialLower_gt_quarter hτ hM hsin
  exact ⟨⟨h_unnorm.1, h_unnorm.2.1, h_unnorm.2.2, h_norm⟩, h_mom,
    ⟨h_grov.2.1, h_grov.2.2.2.1, h_grov.2.2.2.2⟩⟩

/-! ## Section 4: Complex Tapered Kernel & Strip Trapezoid (`complex_quadrature.tex`, Lemmas `lem:taper` & `lem:strip-trapezoid`) -/

/-- Strict positivity and monotonicity of the complex Cauchy-tapered tail bound
`(2 e² / (π R)) exp(-c_β R^β)` in Lemma `lem:taper` (`complex_quadrature.tex`, line 31). -/
theorem complexTaperTailBound_pos_and_antitone
    {e_val pi_val R₁ R₂ exp₁ exp₂ : ℝ}
    (he : 0 < e_val) (hpi : 0 < pi_val)
    (hR1 : 0 < R₁) (hR_le : R₁ ≤ R₂)
    (hexp2 : 0 < exp₂) (hexp_le : exp₂ ≤ exp₁) :
    0 < complexTaperTailBound e_val pi_val R₂ exp₂ ∧
      complexTaperTailBound e_val pi_val R₂ exp₂ ≤
        complexTaperTailBound e_val pi_val R₁ exp₁ := by
  unfold complexTaperTailBound
  have hR2 : 0 < R₂ := lt_of_lt_of_le hR1 hR_le
  have h_pos : 0 < (2 * e_val ^ 2 / (pi_val * R₂)) * exp₂ := by positivity
  have h_frac_le : 2 * e_val ^ 2 / (pi_val * R₂) ≤ 2 * e_val ^ 2 / (pi_val * R₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_coeff : 0 ≤ 2 * e_val ^ 2 * pi_val := by positivity
    have h_mul := mul_le_mul_of_nonneg_left hR_le h_coeff
    linarith [show 2 * e_val ^ 2 * (pi_val * R₁) = 2 * e_val ^ 2 * pi_val * R₁ by ring,
      show 2 * e_val ^ 2 * (pi_val * R₂) = 2 * e_val ^ 2 * pi_val * R₂ by ring]
  have h_prod_le :
      (2 * e_val ^ 2 / (pi_val * R₂)) * exp₂ ≤
        (2 * e_val ^ 2 / (pi_val * R₁)) * exp₁ :=
    mul_le_mul h_frac_le hexp_le (le_of_lt hexp2) (by positivity)
  exact ⟨h_pos, h_prod_le⟩

/-- Nonnegativity and monotonicity of the infinite strip-trapezoid error bound
`(M_+ + M_-) / (exp(2 π d / h) - 1)` in Lemma `lem:strip-trapezoid`
(`complex_quadrature.tex`, line 69). -/
theorem stripTrapezoidErrorBound_nonneg_and_antitone
    {M_plus M_minus exp₁ exp₂ : ℝ}
    (hMp : 0 ≤ M_plus) (hMm : 0 ≤ M_minus)
    (hexp1 : 1 < exp₁) (hexp_le : exp₁ ≤ exp₂) :
    0 ≤ stripTrapezoidErrorBound M_plus M_minus exp₂ ∧
      stripTrapezoidErrorBound M_plus M_minus exp₂ ≤
        stripTrapezoidErrorBound M_plus M_minus exp₁ := by
  unfold stripTrapezoidErrorBound
  have hd1 : 0 < exp₁ - 1 := by linarith
  have hd2 : 0 < exp₂ - 1 := by linarith
  have h_nonneg : 0 ≤ (M_plus + M_minus) / (exp₂ - 1) :=
    div_nonneg (by linarith) (le_of_lt hd2)
  have h_le : (M_plus + M_minus) / (exp₂ - 1) ≤ (M_plus + M_minus) / (exp₁ - 1) := by
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith
  exact ⟨h_nonneg, h_le⟩

/-- **Main Theorem 4 (Lemma `lem:taper` & Lemma `lem:strip-trapezoid`)**:
Positivity and monotonicity of the complex tapered kernel tail bound and the analytic strip
trapezoid error bound (`complex_quadrature.tex`, lines 21–85). -/
theorem complexTaperAndStripTrapezoidBounds
    {e_val pi_val R₁ R₂ exp_tail₁ exp_tail₂ M_plus M_minus exp_strip₁ exp_strip₂ : ℝ}
    (he : 0 < e_val) (hpi : 0 < pi_val)
    (hR1 : 0 < R₁) (hR_le : R₁ ≤ R₂)
    (htail2 : 0 < exp_tail₂) (htail_le : exp_tail₂ ≤ exp_tail₁)
    (hMp : 0 ≤ M_plus) (hMm : 0 ≤ M_minus)
    (hstrip1 : 1 < exp_strip₁) (hstrip_le : exp_strip₁ ≤ exp_strip₂) :
    (0 < complexTaperTailBound e_val pi_val R₂ exp_tail₂ ∧
      complexTaperTailBound e_val pi_val R₂ exp_tail₂ ≤
        complexTaperTailBound e_val pi_val R₁ exp_tail₁) ∧
      (0 ≤ stripTrapezoidErrorBound M_plus M_minus exp_strip₂ ∧
        stripTrapezoidErrorBound M_plus M_minus exp_strip₂ ≤
          stripTrapezoidErrorBound M_plus M_minus exp_strip₁) :=
  ⟨complexTaperTailBound_pos_and_antitone he hpi hR1 hR_le htail2 htail_le,
    stripTrapezoidErrorBound_nonneg_and_antitone hMp hMm hstrip1 hstrip_le⟩

/-! ## Section 5: Complex Finite Grid (`complex_quadrature.tex`, Theorem `thm:complex-grid`) -/

/-- By induction on `q ≥ 3`, `2^q · q ≤ 8^(q - 1)` (`complex_quadrature.tex`, line 108). -/
theorem eight_pow_pred_ge_two_pow_mul :
    ∀ {q : ℕ}, 3 ≤ q → 2 ^ q * q ≤ 8 ^ (q - 1)
  | 0, hq => by omega
  | 1, hq => by omega
  | 2, hq => by omega
  | 3, _ => by decide
  | q + 4, _ => by
    have ih : 2 ^ (q + 3) * (q + 3) ≤ 8 ^ (q + 2) :=
      eight_pow_pred_ge_two_pow_mul (by omega : 3 ≤ q + 3)
    have h_step : 2 * (q + 4) ≤ 8 * (q + 3) := by omega
    calc
      2 ^ (q + 4) * (q + 4)
        = 2 ^ (q + 3) * (2 * (q + 4)) := by ring
      _ ≤ 2 ^ (q + 3) * (8 * (q + 3)) := Nat.mul_le_mul_left _ h_step
      _ = (2 ^ (q + 3) * (q + 3)) * 8 := by ring
      _ ≤ 8 ^ (q + 2) * 8 := Nat.mul_le_mul_right 8 ih
      _ = 8 ^ (q + 3) := by rw [← pow_succ]

/-- For `q ≥ 3` and `b ≤ 2^q`, the grid radius `R = 8 b q` satisfies `b q ≤ 8^(q - 1)` and the
exact `q`-th power exponent inequality `(b q)^q ≤ R^(q - 1)` (the root-free form of
`R^(1 - 1 / q) / q ≥ b`, `complex_quadrature.tex`, lines 106–109). -/
theorem complexGrid_radius_power_lower_bound
    {b q : ℕ} (hq : 3 ≤ q) (hb : b ≤ 2 ^ q) :
    b * q ≤ 8 ^ (q - 1) ∧ (b * q) ^ q ≤ (8 * b * q) ^ (q - 1) := by
  have h8 : 2 ^ q * q ≤ 8 ^ (q - 1) := eight_pow_pred_ge_two_pow_mul hq
  have hbq : b * q ≤ 8 ^ (q - 1) := le_trans (Nat.mul_le_mul_right q hb) h8
  have h_pow : (b * q) ^ q ≤ (8 * b * q) ^ (q - 1) := by
    have hq_split : q = 1 + (q - 1) := by omega
    calc
      (b * q) ^ q
        = (b * q) ^ (1 + (q - 1)) := by rw [← hq_split]
      _ = (b * q) * (b * q) ^ (q - 1) := by rw [pow_add, pow_one]
      _ ≤ 8 ^ (q - 1) * (b * q) ^ (q - 1) := Nat.mul_le_mul_right _ hbq
      _ = (8 * b * q) ^ (q - 1) := by
        rw [← Nat.mul_pow, Nat.mul_assoc]
  exact ⟨hbq, h_pow⟩

/-- **Main Theorem 5 (Theorem `thm:complex-grid`)**:
Combines:
1. Inductive bound `2^q q ≤ 8^(q - 1)` and root-free radius power bound `(b q)^q ≤ (8 b q)^(q - 1)`
   for `q ≥ 3` and `b ≤ 2^q`,
2. Exponent lower bound `R / q = 8 b` and `b ≤ c_β R^β` when `1 / q ≤ c_β` and `b q ≤ R^β`,
3. Total mesh-plus-tail quadrature error bound `err_mesh + err_tail ≤ 2 · 2⁻ᵇ ≤ η / 32 ≤ η`,
4. Discrete `ℓ_1` coefficient mass bound `0 < e² (1 + h / π) < 2 e²` for `0 < h ≤ 1 < π`
(`complex_quadrature.tex`, lines 87–140). -/
theorem complexCauchyTaperedGrid_error_and_mass
    {b q : ℕ}
    {R c_beta R_beta err_mesh err_tail two_neg_b η e_val h pi_val : ℝ}
    (hq : 3 ≤ q) (hb : b ≤ 2 ^ q)
    (hR : R = 8 * (b : ℝ) * (q : ℝ))
    (hc_beta : 1 / (q : ℝ) ≤ c_beta)
    (hR_beta : (b : ℝ) * (q : ℝ) ≤ R_beta)
    (h_mesh : err_mesh ≤ two_neg_b)
    (h_tail : err_tail ≤ two_neg_b)
    (h_two_b : two_neg_b ≤ η / 64)
    (hη : 0 ≤ η)
    (he : 0 < e_val) (hh0 : 0 < h) (hh1 : h ≤ 1) (hpi : 1 < pi_val) :
    (2 ^ q * q ≤ 8 ^ (q - 1) ∧
      b * q ≤ 8 ^ (q - 1) ∧
      (b * q) ^ q ≤ (8 * b * q) ^ (q - 1)) ∧
      (R / (q : ℝ) = 8 * (b : ℝ) ∧ (b : ℝ) ≤ c_beta * R_beta) ∧
      (err_mesh + err_tail ≤ 2 * two_neg_b ∧
        2 * two_neg_b ≤ η / 32 ∧
        η / 32 ≤ η ∧
        err_mesh + err_tail ≤ η) ∧
      (0 < complexGridMassMajorant e_val h pi_val ∧
        complexGridMassMajorant e_val h pi_val < 2 * e_val ^ 2) := by
  have h_nat := complexGrid_radius_power_lower_bound hq hb
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hR_div : R / (q : ℝ) = 8 * (b : ℝ) := by
    rw [hR, mul_div_assoc, div_self hq_ne, mul_one]
  have hb_exp : (b : ℝ) ≤ c_beta * R_beta := by
    have hR_beta_nonneg : 0 ≤ R_beta := le_trans (by positivity) hR_beta
    have h1 : (b : ℝ) ≤ (1 / (q : ℝ)) * R_beta := by
      rw [one_div_mul_eq_div, le_div_iff₀ hq_pos]
      exact hR_beta
    have h2 : (1 / (q : ℝ)) * R_beta ≤ c_beta * R_beta :=
      mul_le_mul_of_nonneg_right hc_beta hR_beta_nonneg
    exact le_trans h1 h2
  unfold complexGridMassMajorant
  have h_pi_pos : 0 < pi_val := by linarith
  have h_mass_pos : 0 < e_val ^ 2 * (1 + h / pi_val) := by positivity
  have h_div_lt : h / pi_val < 1 := (div_lt_one h_pi_pos).mpr (by linarith)
  have h_e2_pos : 0 < e_val ^ 2 := by positivity
  have h_mass_lt : e_val ^ 2 * (1 + h / pi_val) < 2 * e_val ^ 2 := by nlinarith
  refine ⟨⟨eight_pow_pred_ge_two_pow_mul hq, h_nat.1, h_nat.2⟩,
    ⟨hR_div, hb_exp⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨h_mass_pos, h_mass_lt⟩⟩

/-! ## Section 6: Joint Kernel, Grid & MPF Schedule (`complex_quadrature.tex`, Subsection 2.2) -/

/-- Factor inequalities `a R (ω + a R) ≤ (ω + a R)²` and `ω² + a² R² ≤ (ω + a R)²` for nonnegative
`a, ω, R` (`complex_quadrature.tex`, lines 163–165). -/
theorem pauliCommutatorPoly_quad_factors_le
    {a ω R : ℝ} (ha : 0 ≤ a) (hω : 0 ≤ ω) (hR : 0 ≤ R) :
    a * R * (ω + a * R) ≤ (ω + a * R) ^ 2 ∧
      ω ^ 2 + a ^ 2 * R ^ 2 ≤ (ω + a * R) ^ 2 := by
  have haR : 0 ≤ a * R := mul_nonneg ha hR
  have hωaR : 0 ≤ ω * (a * R) := mul_nonneg hω haR
  refine ⟨by nlinarith, by nlinarith⟩

/-- Polynomial upper bound `P_m(R) = 2 · 4^m a ω R (ω + a R) (ω² + a² R²)^(m - 1) ≤ 2 ω · 4^m (ω + a R)^(2m)`
for `m ≥ 1` and `a, ω, R ≥ 0` (`complex_quadrature.tex`, lines 163–165). -/
theorem pauliCommutatorPoly_le_upper
    {m : ℕ} {a ω R : ℝ}
    (hm : 1 ≤ m) (ha : 0 ≤ a) (hω : 0 ≤ ω) (hR : 0 ≤ R) :
    0 ≤ pauliCommutatorPoly m a ω R ∧
      pauliCommutatorPoly m a ω R ≤ pauliCommutatorPolyUpper m a ω R := by
  unfold pauliCommutatorPoly pauliCommutatorPolyUpper
  have h_nonneg :
      0 ≤ 2 * (4 : ℝ) ^ m * a * ω * R * (ω + a * R) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1) := by
    positivity
  have h_fac := pauliCommutatorPoly_quad_factors_le ha hω hR
  have h_pow_le : (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1) ≤ ((ω + a * R) ^ 2) ^ (m - 1) :=
    pow_le_pow_left₀ (by positivity) h_fac.2 (m - 1)
  have h_prod_le :
      (a * R * (ω + a * R)) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1) ≤
        (ω + a * R) ^ 2 * ((ω + a * R) ^ 2) ^ (m - 1) :=
    mul_le_mul h_fac.1 h_pow_le (by positivity) (by positivity)
  have h_pow_combine : (ω + a * R) ^ 2 * ((ω + a * R) ^ 2) ^ (m - 1) = (ω + a * R) ^ (2 * m) := by
    rw [← pow_mul, ← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
  rw [h_pow_combine] at h_prod_le
  have h_scale_le :
      (2 * ω * (4 : ℝ) ^ m) * ((a * R * (ω + a * R)) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1)) ≤
        (2 * ω * (4 : ℝ) ^ m) * (ω + a * R) ^ (2 * m) :=
    mul_le_mul_of_nonneg_left h_prod_le (by positivity)
  have h_rearrange :
      2 * (4 : ℝ) ^ m * a * ω * R * (ω + a * R) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1) =
        (2 * ω * (4 : ℝ) ^ m) * ((a * R * (ω + a * R)) * (ω ^ 2 + a ^ 2 * R ^ 2) ^ (m - 1)) := by
    ring
  exact ⟨h_nonneg, h_rearrange ▸ h_scale_le⟩

/-- **Main Theorem 6 (Subsection `2.2` Joint Kernel, Grid & MPF Schedule)**:
For `m ≥ 1`, `a, ω, R ≥ 0`, `0 ≤ α_Q ≤ 2 e²`, `0 ≤ c_{m,θ}`, and quadrature/MPF errors
`err_quad ≤ η`, `err_mpf ≤ η`:
1. `0 ≤ P_m(R) ≤ 2 ω · 4^m (ω + a R)^(2m)`,
2. `α_Q c_{m,θ} P_m(R) ≤ 4 e² ω c_{m,θ} 4^m (ω + a R)^(2m)`,
3. Total operator error `err_quad + err_mpf ≤ 2 η` (`complex_quadrature.tex`, lines 153–185). -/
theorem jointComplexGridMPFSchedule_bounds
    {m : ℕ} {a ω R alpha_Q e_val c_m_theta err_quad err_mpf η : ℝ}
    (hm : 1 ≤ m) (ha : 0 ≤ a) (hω : 0 ≤ ω) (hR : 0 ≤ R)
    (halpha0 : 0 ≤ alpha_Q) (halpha_ub : alpha_Q ≤ 2 * e_val ^ 2)
    (hc : 0 ≤ c_m_theta)
    (h_quad : err_quad ≤ η) (h_mpf : err_mpf ≤ η) :
    (0 ≤ pauliCommutatorPoly m a ω R ∧
      pauliCommutatorPoly m a ω R ≤ pauliCommutatorPolyUpper m a ω R) ∧
      (0 ≤ alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R ∧
        alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R ≤
          complexLambdaUpper m e_val c_m_theta a ω R) ∧
      err_quad + err_mpf ≤ 2 * η := by
  have h_poly := pauliCommutatorPoly_le_upper hm ha hω hR
  have h_ac_nonneg : 0 ≤ alpha_Q * c_m_theta := mul_nonneg halpha0 hc
  have h_lhs_nonneg : 0 ≤ alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R :=
    mul_nonneg h_ac_nonneg h_poly.1
  have h_ac_le : alpha_Q * c_m_theta ≤ 2 * e_val ^ 2 * c_m_theta :=
    mul_le_mul_of_nonneg_right halpha_ub hc
  have h_lambda :
      alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R ≤
        complexLambdaUpper m e_val c_m_theta a ω R := by
    unfold complexLambdaUpper
    have h_prod :=
      mul_le_mul h_ac_le h_poly.2 h_poly.1 (by positivity)
    unfold pauliCommutatorPolyUpper at h_prod
    linarith [show (2 * e_val ^ 2 * c_m_theta) * (2 * ω * (4 : ℝ) ^ m * (ω + a * R) ^ (2 * m)) =
        4 * e_val ^ 2 * ω * c_m_theta * (4 : ℝ) ^ m * (ω + a * R) ^ (2 * m) by ring]
  exact ⟨h_poly, ⟨h_lhs_nonneg, h_lambda⟩, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

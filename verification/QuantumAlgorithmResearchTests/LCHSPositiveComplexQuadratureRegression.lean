import QuantumAlgorithmResearch.LCHSCommutatorScaling.PositiveComplexQuadrature
/-!
# LCHS Positive Quadrature Sharp Radius, Rational Cauchy Rule, and Complex Tapered Grid Regression

This regression module verifies the public declarations, independent `Prop` restatements,
concrete numerical consumers, and axiom footprints for
`QuantumAlgorithmResearch.LCHSCommutatorScaling` (`PositiveComplexQuadratureModel.lean` and
`PositiveComplexQuadrature.lean`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PositiveComplexQuadratureRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Independent `Prop` Restatements of All 20 Theorems (6 Main + 14 Spec) -/

example :
    ∀ {cos_kt : ℝ}, 1 / 2 ≤ cos_kt → cos_kt ≤ 1 →
      3 * (1 - cos_kt) ≤ trigDoublingExpr cos_kt :=
  @trigDoublingExpr_ge_three_mul

example :
    ∀ {t E : ℝ}, t ≤ 4 * E → E ≤ 1 / 32 →
      t ≤ 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 2 ∧ t < 1 / 2 :=
  @sharpRadius_step_lt_half

example :
    ∀ {cos_kt R pi_val t E : ℝ},
      1 / 2 ≤ cos_kt → cos_kt ≤ 1 →
      0 < R → 0 < pi_val →
      t = pi_val / (3 * R) → t ≤ 4 * E →
      0 < E → E ≤ 1 / 32 →
        3 * (1 - cos_kt) ≤ trigDoublingExpr cos_kt ∧
          (t ≤ 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 2 ∧ t < 1 / 2) ∧
          (0 < sharpRadiusLowerBound pi_val E ∧ sharpRadiusLowerBound pi_val E ≤ R) :=
  @positiveQuadratureSharpRadius

example :
    momentConstantD 1 = 1 ∧ momentConstantBeta 1 = 1 / 16 :=
  momentConstantD_one_and_beta_one

example :
    ∀ {p : ℕ}, 1 ≤ p → 0 < momentConstantD p :=
  @momentConstantD_pos

example :
    ∀ {p : ℕ}, 1 ≤ p → 0 < momentConstantBeta p :=
  @momentConstantBeta_pos

example :
    ∀ {p : ℕ} {E : ℝ},
      1 ≤ p → 0 < E →
      E ≤ (momentConstantD p) ^ 2 / ((p : ℝ) * (2 : ℝ) ^ (2 * p + 1)) →
        (momentConstantD 1 = 1 ∧ momentConstantBeta 1 = 1 / 16) ∧
          (0 < momentConstantD p ∧ 0 < momentConstantBeta p) ∧
          (0 < momentTestPoint p E ∧
            momentTestPoint p E ≤ momentConstantD p / ((p : ℝ) * (2 : ℝ) ^ (p - 1))) ∧
          momentConstantD p * momentTestPoint p E / 2 ≤
            momentTaylorLower p (momentTestPoint p E) ∧
          (momentConstantD p * momentTestPoint p E / 2 - (2 : ℝ) ^ p * E =
              momentConstantD p * momentTestPoint p E / 4 ∧
            0 < momentConstantD p * momentTestPoint p E / 4) ∧
          0 < momentConstantBeta p / E ^ (2 * p - 1) :=
  @higherAbsoluteMomentsLowerBound

example :
    ∀ {h pi_val nu K D B : ℝ},
      0 < K → 1 ≤ D → nu ≤ D →
      B = K * D → h = 1 / B →
      0 < pi_val → pi_val < 4 →
        cauchyUnnormalizedError h pi_val nu K ≤ (3 + pi_val / 2) / K ∧
          (3 + pi_val / 2) / K < 5 / K ∧
          cauchyUnnormalizedError h pi_val nu K < 5 / K :=
  @cauchyUnnormalizedError_le_and_lt

example :
    ∀ {K : ℝ} {q : ℕ}, 2 ≤ q → 1 ≤ K →
      0 ≤ cauchyMomentLowerBound K q ∧
        cauchyMomentLowerBound K q ≤ cauchyMomentUpperBound K q :=
  @cauchyMomentBounds_nonneg_and_le

example :
    ∀ {τ_0 M sin2theta : ℝ},
      0 < τ_0 → 8 / τ_0 ≤ M → τ_0 ≤ sin2theta →
        32 ≤ 4 * M * sin2theta ∧
          15 / 32 ≤ groverRandomTrialLower M sin2theta ∧
          (1 / 4 : ℝ) < 15 / 32 ∧
          (1 / 4 : ℝ) < groverRandomTrialLower M sin2theta ∧
          (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower M sin2theta :=
  @groverRandomTrialLower_gt_quarter

example :
    ∀ {η h pi_val nu K D B τ_0 M sin2theta : ℝ} {q : ℕ},
      0 < η → 10 / η ≤ K →
      1 ≤ D → nu ≤ D →
      B = K * D → h = 1 / B →
      0 < pi_val → pi_val < 4 →
      2 ≤ q → 1 ≤ K →
      0 < τ_0 → 8 / τ_0 ≤ M → τ_0 ≤ sin2theta →
        (cauchyUnnormalizedError h pi_val nu K ≤ (3 + pi_val / 2) / K ∧
          (3 + pi_val / 2) / K < 5 / K ∧
          cauchyUnnormalizedError h pi_val nu K < 5 / K ∧
          10 / K ≤ η) ∧
          (0 ≤ cauchyMomentLowerBound K q ∧
            cauchyMomentLowerBound K q ≤ cauchyMomentUpperBound K q) ∧
          (15 / 32 ≤ groverRandomTrialLower M sin2theta ∧
            (1 / 4 : ℝ) < groverRandomTrialLower M sin2theta ∧
            (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower M sin2theta) :=
  @rationalCauchyRule_and_amplification

example :
    ∀ {e_val pi_val R₁ R₂ exp₁ exp₂ : ℝ},
      0 < e_val → 0 < pi_val →
      0 < R₁ → R₁ ≤ R₂ →
      0 < exp₂ → exp₂ ≤ exp₁ →
        0 < complexTaperTailBound e_val pi_val R₂ exp₂ ∧
          complexTaperTailBound e_val pi_val R₂ exp₂ ≤
            complexTaperTailBound e_val pi_val R₁ exp₁ :=
  @complexTaperTailBound_pos_and_antitone

example :
    ∀ {M_plus M_minus exp₁ exp₂ : ℝ},
      0 ≤ M_plus → 0 ≤ M_minus →
      1 < exp₁ → exp₁ ≤ exp₂ →
        0 ≤ stripTrapezoidErrorBound M_plus M_minus exp₂ ∧
          stripTrapezoidErrorBound M_plus M_minus exp₂ ≤
            stripTrapezoidErrorBound M_plus M_minus exp₁ :=
  @stripTrapezoidErrorBound_nonneg_and_antitone

example :
    ∀ {e_val pi_val R₁ R₂ exp_tail₁ exp_tail₂ M_plus M_minus exp_strip₁ exp_strip₂ : ℝ},
      0 < e_val → 0 < pi_val →
      0 < R₁ → R₁ ≤ R₂ →
      0 < exp_tail₂ → exp_tail₂ ≤ exp_tail₁ →
      0 ≤ M_plus → 0 ≤ M_minus →
      1 < exp_strip₁ → exp_strip₁ ≤ exp_strip₂ →
        (0 < complexTaperTailBound e_val pi_val R₂ exp_tail₂ ∧
          complexTaperTailBound e_val pi_val R₂ exp_tail₂ ≤
            complexTaperTailBound e_val pi_val R₁ exp_tail₁) ∧
          (0 ≤ stripTrapezoidErrorBound M_plus M_minus exp_strip₂ ∧
            stripTrapezoidErrorBound M_plus M_minus exp_strip₂ ≤
              stripTrapezoidErrorBound M_plus M_minus exp_strip₁) :=
  @complexTaperAndStripTrapezoidBounds

example :
    ∀ {q : ℕ}, 3 ≤ q → 2 ^ q * q ≤ 8 ^ (q - 1) :=
  @eight_pow_pred_ge_two_pow_mul

example :
    ∀ {b q : ℕ}, 3 ≤ q → b ≤ 2 ^ q →
      b * q ≤ 8 ^ (q - 1) ∧ (b * q) ^ q ≤ (8 * b * q) ^ (q - 1) :=
  @complexGrid_radius_power_lower_bound

example :
    ∀ {b q : ℕ}
      {R c_beta R_beta err_mesh err_tail two_neg_b η e_val h pi_val : ℝ},
      3 ≤ q → b ≤ 2 ^ q →
      R = 8 * (b : ℝ) * (q : ℝ) →
      1 / (q : ℝ) ≤ c_beta →
      (b : ℝ) * (q : ℝ) ≤ R_beta →
      err_mesh ≤ two_neg_b →
      err_tail ≤ two_neg_b →
      two_neg_b ≤ η / 64 →
      0 ≤ η →
      0 < e_val → 0 < h → h ≤ 1 → 1 < pi_val →
        (2 ^ q * q ≤ 8 ^ (q - 1) ∧
          b * q ≤ 8 ^ (q - 1) ∧
          (b * q) ^ q ≤ (8 * b * q) ^ (q - 1)) ∧
          (R / (q : ℝ) = 8 * (b : ℝ) ∧ (b : ℝ) ≤ c_beta * R_beta) ∧
          (err_mesh + err_tail ≤ 2 * two_neg_b ∧
            2 * two_neg_b ≤ η / 32 ∧
            η / 32 ≤ η ∧
            err_mesh + err_tail ≤ η) ∧
          (0 < complexGridMassMajorant e_val h pi_val ∧
            complexGridMassMajorant e_val h pi_val < 2 * e_val ^ 2) :=
  @complexCauchyTaperedGrid_error_and_mass

example :
    ∀ {a ω R : ℝ}, 0 ≤ a → 0 ≤ ω → 0 ≤ R →
      a * R * (ω + a * R) ≤ (ω + a * R) ^ 2 ∧
        ω ^ 2 + a ^ 2 * R ^ 2 ≤ (ω + a * R) ^ 2 :=
  @pauliCommutatorPoly_quad_factors_le

example :
    ∀ {m : ℕ} {a ω R : ℝ}, 1 ≤ m → 0 ≤ a → 0 ≤ ω → 0 ≤ R →
      0 ≤ pauliCommutatorPoly m a ω R ∧
        pauliCommutatorPoly m a ω R ≤ pauliCommutatorPolyUpper m a ω R :=
  @pauliCommutatorPoly_le_upper

example :
    ∀ {m : ℕ} {a ω R alpha_Q e_val c_m_theta err_quad err_mpf η : ℝ},
      1 ≤ m → 0 ≤ a → 0 ≤ ω → 0 ≤ R →
      0 ≤ alpha_Q → alpha_Q ≤ 2 * e_val ^ 2 →
      0 ≤ c_m_theta →
      err_quad ≤ η → err_mpf ≤ η →
        (0 ≤ pauliCommutatorPoly m a ω R ∧
          pauliCommutatorPoly m a ω R ≤ pauliCommutatorPolyUpper m a ω R) ∧
          (0 ≤ alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R ∧
            alpha_Q * c_m_theta * pauliCommutatorPoly m a ω R ≤
              complexLambdaUpper m e_val c_m_theta a ω R) ∧
          err_quad + err_mpf ≤ 2 * η :=
  @jointComplexGridMPFSchedule_bounds

/-! ## Concrete Numerical Consumers -/

theorem consumer_sharp_radius_at_E_inv_64 :
    3 * (1 - (3 / 4 : ℝ)) ≤ trigDoublingExpr (3 / 4) ∧
      ((1 / 16 : ℝ) ≤ 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 2 ∧ (1 / 16 : ℝ) < 1 / 2) ∧
      (0 < sharpRadiusLowerBound 3 (1 / 64) ∧ sharpRadiusLowerBound 3 (1 / 64) ≤ 16) :=
  positiveQuadratureSharpRadius
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_higher_moments_p_eq_1 :
    (momentConstantD 1 = 1 ∧ momentConstantBeta 1 = 1 / 16) ∧
      (0 < momentConstantD 1 ∧ 0 < momentConstantBeta 1) ∧
      (0 < momentTestPoint 1 (1 / 16) ∧
        momentTestPoint 1 (1 / 16) ≤ momentConstantD 1 / (((1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 - 1))) ∧
      momentConstantD 1 * momentTestPoint 1 (1 / 16) / 2 ≤
        momentTaylorLower 1 (momentTestPoint 1 (1 / 16)) ∧
      (momentConstantD 1 * momentTestPoint 1 (1 / 16) / 2 - (2 : ℝ) ^ 1 * (1 / 16) =
          momentConstantD 1 * momentTestPoint 1 (1 / 16) / 4 ∧
        0 < momentConstantD 1 * momentTestPoint 1 (1 / 16) / 4) ∧
      0 < momentConstantBeta 1 / (1 / 16 : ℝ) ^ (2 * 1 - 1) :=
  @higherAbsoluteMomentsLowerBound 1 (1 / 16) (by decide) (by norm_num)
    (by unfold momentConstantD; norm_num)

theorem consumer_rational_cauchy_and_grover :
    (cauchyUnnormalizedError (1 / 80) (314 / 100) 2 40 ≤ (3 + (314 / 100) / 2) / 40 ∧
      (3 + (314 / 100 : ℝ) / 2) / 40 < 5 / 40 ∧
      cauchyUnnormalizedError (1 / 80) (314 / 100) 2 40 < 5 / 40 ∧
      (10 : ℝ) / 40 ≤ 1 / 4) ∧
      (0 ≤ cauchyMomentLowerBound 40 2 ∧
        cauchyMomentLowerBound 40 2 ≤ cauchyMomentUpperBound 40 2) ∧
      (15 / 32 ≤ groverRandomTrialLower 32 (1 / 4) ∧
        (1 / 4 : ℝ) < groverRandomTrialLower 32 (1 / 4) ∧
        (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower 32 (1 / 4)) :=
  @rationalCauchyRule_and_amplification (1 / 4) (1 / 80) (314 / 100) 2 40 2 80 (1 / 4) 32 (1 / 4) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_complex_taper_and_strip :
    (0 < complexTaperTailBound (272 / 100) (314 / 100) 192 (1 / 128) ∧
      complexTaperTailBound (272 / 100) (314 / 100) 192 (1 / 128) ≤
        complexTaperTailBound (272 / 100) (314 / 100) 144 (1 / 64)) ∧
      (0 ≤ stripTrapezoidErrorBound 10 10 1000 ∧
        stripTrapezoidErrorBound 10 10 1000 ≤ stripTrapezoidErrorBound 10 10 500) :=
  complexTaperAndStripTrapezoidBounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem consumer_complex_grid_b6_q3 :
    (2 ^ 3 * 3 ≤ 8 ^ (3 - 1) ∧
      6 * 3 ≤ 8 ^ (3 - 1) ∧
      (6 * 3) ^ 3 ≤ (8 * 6 * 3) ^ (3 - 1)) ∧
      ((144 : ℝ) / (3 : ℝ) = 8 * (6 : ℝ) ∧ (6 : ℝ) ≤ (1 / 2) * 20) ∧
      ((1 / 64 : ℝ) + 1 / 64 ≤ 2 * (1 / 64) ∧
        2 * (1 / 64 : ℝ) ≤ 1 / 32 ∧
        (1 : ℝ) / 32 ≤ 1 ∧
        (1 / 64 : ℝ) + 1 / 64 ≤ 1) ∧
      (0 < complexGridMassMajorant (272 / 100) (1 / 28) (314 / 100) ∧
        complexGridMassMajorant (272 / 100) (1 / 28) (314 / 100) < 2 * (272 / 100) ^ 2) :=
  complexCauchyTaperedGrid_error_and_mass
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_joint_schedule_m2 :
    (0 ≤ pauliCommutatorPoly 2 1 2 10 ∧
      pauliCommutatorPoly 2 1 2 10 ≤ pauliCommutatorPolyUpper 2 1 2 10) ∧
      (0 ≤ (14 : ℝ) * 5 * pauliCommutatorPoly 2 1 2 10 ∧
        (14 : ℝ) * 5 * pauliCommutatorPoly 2 1 2 10 ≤
          complexLambdaUpper 2 3 5 1 2 10) ∧
      (1 / 32 : ℝ) + 1 / 32 ≤ 2 * (1 / 16) :=
  jointComplexGridMPFSchedule_bounds
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_higher_moments_p_eq_2 :
    0 < momentConstantD 2 ∧ 0 < momentConstantBeta 2 :=
  ⟨momentConstantD_pos (by decide), momentConstantBeta_pos (by decide)⟩

theorem consumer_eight_pow_pred_q4 :
    2 ^ 4 * 4 ≤ 8 ^ (4 - 1) ∧
      (12 * 4 ≤ 8 ^ (4 - 1) ∧ (12 * 4) ^ 4 ≤ (8 * 12 * 4) ^ (4 - 1)) :=
  ⟨eight_pow_pred_ge_two_pow_mul (by decide),
    complexGrid_radius_power_lower_bound (by decide) (by decide)⟩

theorem consumer_cauchy_moments_q4 :
    0 ≤ cauchyMomentLowerBound 100 4 ∧
      cauchyMomentLowerBound 100 4 ≤ cauchyMomentUpperBound 100 4 :=
  cauchyMomentBounds_nonneg_and_le (by decide) (by norm_num)

theorem consumer_grover_amplification_tau_inv_8 :
    32 ≤ 4 * (64 : ℝ) * (1 / 8) ∧
      15 / 32 ≤ groverRandomTrialLower 64 (1 / 8) ∧
      (1 / 4 : ℝ) < 15 / 32 ∧
      (1 / 4 : ℝ) < groverRandomTrialLower 64 (1 / 8) ∧
      (1 / 8 : ℝ) < (1 / 2) * groverRandomTrialLower 64 (1 / 8) :=
  @groverRandomTrialLower_gt_quarter (1 / 8) 64 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## Axiom Footprint Verification -/

#print axioms trigDoublingExpr_ge_three_mul
#print axioms sharpRadius_step_lt_half
#print axioms positiveQuadratureSharpRadius
#print axioms momentConstantD_one_and_beta_one
#print axioms momentConstantD_pos
#print axioms momentConstantBeta_pos
#print axioms higherAbsoluteMomentsLowerBound
#print axioms cauchyUnnormalizedError_le_and_lt
#print axioms cauchyMomentBounds_nonneg_and_le
#print axioms groverRandomTrialLower_gt_quarter
#print axioms rationalCauchyRule_and_amplification
#print axioms complexTaperTailBound_pos_and_antitone
#print axioms stripTrapezoidErrorBound_nonneg_and_antitone
#print axioms complexTaperAndStripTrapezoidBounds
#print axioms eight_pow_pred_ge_two_pow_mul
#print axioms complexGrid_radius_power_lower_bound
#print axioms complexCauchyTaperedGrid_error_and_mass
#print axioms pauliCommutatorPoly_quad_factors_le
#print axioms pauliCommutatorPoly_le_upper
#print axioms jointComplexGridMPFSchedule_bounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PositiveComplexQuadratureRegression

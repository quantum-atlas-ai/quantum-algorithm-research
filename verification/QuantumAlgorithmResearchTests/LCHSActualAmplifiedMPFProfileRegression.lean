import QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplifiedMPFProfile
/-!
# LCHS Actual OAA Amplification Word, Fixed-Quadrature Simulation, Pauli Commutator Profile, and Moment Barrier Regression

This regression module verifies the public declarations, independent `Prop` restatements,
concrete numerical consumers, and axiom footprints for
`QuantumAlgorithmResearch.LCHSCommutatorScaling` (`ActualAmplifiedMPFProfileModel.lean` and
`ActualAmplifiedMPFProfile.lean`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplifiedMPFProfileRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Independent `Prop` Restatements of All 21 Theorems (6 Main + 15 Spec) -/

example :
    ∀ {v1 v2 : ℝ}, v1 ^ 2 = 1 → v2 ^ 2 = 1 →
      (rawFourthOrderMPF v1 v2) ^ 2 = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 ∧
        1 ≤ (rawFourthOrderMPF v1 v2) ^ 2 :=
  @rawFourthOrderMPF_sq_identity

example :
    ∀ {cos_phi : ℝ}, cos_phi < 1 →
      rawFourthOrderGramCos cos_phi = 1 + 8 * (1 - cos_phi) / 9 ∧
        1 < rawFourthOrderGramCos cos_phi :=
  @rawFourthOrderGramCos_gt_one

example :
    ∀ {sin_h cos_h : ℝ}, 0 < sin_h → cos_h < 1 →
      strangPauliZCoeffDiff sin_h cos_h = sin_h * (1 - cos_h) ∧
        0 < strangPauliZCoeffDiff sin_h cos_h :=
  @strangPauliZCoeffDiff_pos

example :
    ∀ {v1 v2 cos_phi sin_h cos_h : ℝ},
      v1 ^ 2 = 1 → v2 ^ 2 = 1 →
      cos_phi < 1 →
      0 < sin_h → cos_h < 1 →
        ((rawFourthOrderMPF v1 v2) ^ 2 = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 ∧
          1 ≤ (rawFourthOrderMPF v1 v2) ^ 2) ∧
          (rawFourthOrderGramCos cos_phi = 1 + 8 * (1 - cos_phi) / 9 ∧
            1 < rawFourthOrderGramCos cos_phi) ∧
          (strangPauliZCoeffDiff sin_h cos_h = sin_h * (1 - cos_h) ∧
            0 < strangPauliZCoeffDiff sin_h cos_h) :=
  @rawFourthOrderMPF_noncontraction_and_strang_witness

example :
    ∀ {q : ℕ} {A pi_val s : ℝ},
      1 ≤ A → A ≤ (q : ℝ) →
      0 < pi_val → pi_val < 4 →
      2 * oaaWordDegree q / pi_val ≤ s →
        3 ≤ oaaWordDegree q ∧
          A < 2 * oaaWordDegree q / pi_val ∧
          A < s :=
  @oaaWordDegree_and_scale_gt_mass

example :
    ∀ (s A : ℝ),
      oaaPaddingHalfWeight s A + (-oaaPaddingHalfWeight s A) = 0 ∧
        A + 2 * oaaPaddingHalfWeight s A = s :=
  oaaPadding_cancellation_and_mass

example :
    ∀ {pi_val : ℝ}, 0 < pi_val → pi_val < 16 / 5 →
      1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 ∧
        (pi_val / 2) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) = 4 * pi_val ^ 2 / 7 ∧
        4 * pi_val ^ 2 / 7 < 16 :=
  @oaaDerivativeBound_sq_lt_sixteen

example :
    ∀ {q : ℕ} {A pi_val s η : ℝ},
      1 ≤ A → A ≤ (q : ℝ) →
      0 < pi_val → pi_val < 16 / 5 →
      2 * oaaWordDegree q / pi_val ≤ s →
        (3 ≤ oaaWordDegree q ∧
          A < 2 * oaaWordDegree q / pi_val ∧
          A < s) ∧
          (oaaPaddingHalfWeight s A + (-oaaPaddingHalfWeight s A) = 0 ∧
            A + 2 * oaaPaddingHalfWeight s A = s) ∧
          ((pi_val / 2) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) = 4 * pi_val ^ 2 / 7 ∧
            4 * pi_val ^ 2 / 7 < 16) ∧
          (oaaPolarPlusLipschitzError η = 6 * η ∧
            (1 / 2 < η → (2 : ℝ) < 4 * η ∧ 4 * η < 6 * η)) :=
  @actualAmplificationWord_six_factor_bound

example :
    ∀ (C_m Φ_i R_m_delta : ℝ) {Δ T r : ℝ} (p : ℕ),
      0 < r → Δ = T / r →
        6 * r * rawMPFStepBound C_m Δ Φ_i R_m_delta p =
          6 * C_m * T ^ (p + 1) * Φ_i / r ^ p + 6 * r * R_m_delta :=
  @amplifiedNodeTelescoping_identity

example :
    ∀ {C_m T Λ r α_Q R_m_delta ε_sim : ℝ} {p : ℕ},
      0 < r → 0 < ε_sim →
      12 * C_m * T ^ (p + 1) * Λ / ε_sim ≤ r ^ p →
      6 * r * α_Q * R_m_delta ≤ ε_sim / 2 →
        6 * C_m * T ^ (p + 1) * Λ / r ^ p ≤ ε_sim / 2 ∧
          amplifiedOuterErrorBound C_m T Λ r α_Q R_m_delta p ≤ ε_sim :=
  @amplifiedSchedule_error_le_eps_sim

example :
    ∀ {e τ ε_state : ℝ},
      0 < τ → 0 < ε_state → ε_state ≤ 1 → e ≤ ε_state * τ / 4 →
        τ / 2 ≤ τ - e ∧
          pureStateNormalizedErrorBound e τ ≤ ε_state / 2 ∧
          ε_state / 2 < ε_state ∧
          pureStateNormalizedErrorBound e τ < ε_state :=
  @pureStateOutputError_bounds

example :
    ∀ (C_m Φ_i : ℝ) {Δ T Λ r α_Q R_m_delta ε_sim e τ ε_state : ℝ} (p : ℕ),
      0 < r → Δ = T / r →
      0 < ε_sim →
      12 * C_m * T ^ (p + 1) * Λ / ε_sim ≤ r ^ p →
      6 * r * α_Q * R_m_delta ≤ ε_sim / 2 →
      0 < τ → 0 < ε_state → ε_state ≤ 1 → e ≤ ε_state * τ / 4 →
        6 * r * rawMPFStepBound C_m Δ Φ_i R_m_delta p =
          6 * C_m * T ^ (p + 1) * Φ_i / r ^ p + 6 * r * R_m_delta ∧
          (6 * C_m * T ^ (p + 1) * Λ / r ^ p ≤ ε_sim / 2 ∧
            amplifiedOuterErrorBound C_m T Λ r α_Q R_m_delta p ≤ ε_sim) ∧
          (τ / 2 ≤ τ - e ∧
            pureStateNormalizedErrorBound e τ ≤ ε_state / 2 ∧
            pureStateNormalizedErrorBound e τ < ε_state) :=
  @fixedQuadratureAmplifiedSimulation_bounds

example :
    ∀ {D_star d_j l_j sum_b_d_pow ε : ℝ} {p : ℕ},
      0 < d_j → 0 < D_star →
      d_j * l_j ≤ D_star →
      0 < ε → sum_b_d_pow / ε ≤ D_star ^ p →
        l_j ≤ minimaxNodeSchedule D_star d_j ∧
          d_j * minimaxNodeSchedule D_star d_j = D_star ∧
          sum_b_d_pow / D_star ^ p ≤ ε :=
  @coherentMinimaxSchedule_feasibility

example :
    ∀ {b r0 h : ℝ} (p : ℕ),
      0 < r0 → (p : ℝ) * b = h * r0 ^ (p + 1) →
        (p : ℝ) * (b / r0 ^ p) = h * r0 ∧
          (p : ℝ) * remainderTradeoff b r0 h p = ((p : ℝ) + 1) * h * r0 :=
  @remainderTradeoff_stationary_value

example :
    ∀ {D_star d_j l_j sum_b_d_pow ε b_j r_j S b r0 h : ℝ} (p : ℕ),
      0 < d_j → 0 < D_star →
      d_j * l_j ≤ D_star →
      0 < ε → sum_b_d_pow / ε ≤ D_star ^ p →
      0 < r_j → b_j * (S / ε) = d_j * r_j ^ (p + 1) →
      0 < r0 → (p : ℝ) * b = h * r0 ^ (p + 1) →
        (l_j ≤ minimaxNodeSchedule D_star d_j ∧
          d_j * minimaxNodeSchedule D_star d_j = D_star ∧
          sum_b_d_pow / D_star ^ p ≤ ε) ∧
          (b_j / r_j ^ p) * (S / ε) = d_j * r_j ∧
          ((p : ℝ) * (b / r0 ^ p) = h * r0 ∧
            (p : ℝ) * remainderTradeoff b r0 h p = ((p : ℝ) + 1) * h * r0) :=
  @heterogeneousScheduleOptimization_bounds

example :
    ∀ {r : ℕ} {ω a z : ℝ},
      1 ≤ r → 0 < ω ^ 2 + a ^ 2 * z ^ 2 →
        pauliOddCommutatorSum r ω a z = pauliProfileD ω a z * (pauliProfileB ω a z) ^ r :=
  @pauliOddCommutatorSum_eq_D_mul_B_pow

example :
    ∀ (x y : ℝ) {ω a z : ℝ},
      0 < ω ^ 2 + a ^ 2 * z ^ 2 →
        2 * x * y ≤ x ^ 2 + y ^ 2 ∧
          2 * x ^ 2 * y ^ 2 * (x + y) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 3 ∧
          (pauliProfileD ω a z) ^ 2 ≤ pauliProfileB ω a z / 2 :=
  @pauliProfile_xy_and_D_sq_le_half_B

example :
    ∀ (θ : ℝ) {ω a z R_Q : ℝ},
      0 ≤ a → 0 ≤ ω → 0 ≤ z → z ≤ R_Q → 0 < ω + a * R_Q →
        pauliProfileB ω a z ≤ 4 * (ω + a * R_Q) ^ 2 ∧
          (pauliRationalStepRadius θ ω a R_Q) ^ 2 * pauliProfileB ω a z ≤ θ ^ 2 :=
  @pauliRationalStepRadius_t_z_le_theta_sq

example :
    ∀ {r : ℕ} (x y : ℝ) {θ ω a z R_Q M_1 M_2 : ℝ},
      1 ≤ r →
      0 ≤ a → 0 ≤ ω → 0 ≤ z → z ≤ R_Q →
      0 < ω ^ 2 + a ^ 2 * z ^ 2 →
      0 < ω + a * R_Q →
      0 ≤ M_1 → 0 ≤ M_2 →
      θ ^ 2 < 1 →
        pauliOddCommutatorSum r ω a z = pauliProfileD ω a z * (pauliProfileB ω a z) ^ r ∧
          (2 * x * y ≤ x ^ 2 + y ^ 2 ∧
            2 * x ^ 2 * y ^ 2 * (x + y) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 3 ∧
            (pauliProfileD ω a z) ^ 2 ≤ pauliProfileB ω a z / 2) ∧
          (pauliProfileB ω a z ≤ 4 * (ω + a * R_Q) ^ 2 ∧
            (pauliRationalStepRadius θ ω a R_Q) ^ 2 * pauliProfileB ω a z ≤ θ ^ 2) ∧
          (0 ≤ pauliFirstOrderMomentProfile a ω M_1 M_2 ∧
            pauliFirstOrderMomentProfile a ω M_1 M_2 ≤
              pauliFirstOrderMomentProfile a ω M_1 M_2 / (1 - θ ^ 2)) :=
  @exactPauliCommutatorAndFiniteProfile_bounds

example :
    ∀ {α E x M_2 : ℝ},
      0 < α → 0 < E → E ≤ 1 / 4 →
      x = 4 * E →
      E ≤ (x ^ 2 / 2) * (M_2 / α) →
        0 < x ∧ x ≤ 1 ∧ x / 2 - E = E ∧
          (x ^ 2 / 2) * (M_2 / α) = 8 * E ^ 2 * M_2 / α ∧
          0 < secondMomentBarrierLowerBound α E ∧
          secondMomentBarrierLowerBound α E ≤ M_2 :=
  @momentBarrier_test_point_and_m2_bound

example :
    ∀ {α E x M_2 R_max : ℝ},
      0 < α → 0 < E → E ≤ 1 / 4 →
      x = 4 * E →
      E ≤ (x ^ 2 / 2) * (M_2 / α) →
      M_2 ≤ α * R_max ^ 2 →
        (0 < x ∧ x ≤ 1 ∧ x / 2 - E = E) ∧
          (x ^ 2 / 2) * (M_2 / α) = 8 * E ^ 2 * M_2 / α ∧
          (0 < secondMomentBarrierLowerBound α E ∧
            secondMomentBarrierLowerBound α E ≤ M_2) ∧
          (0 < radiusSqBarrierLowerBound E ∧
            radiusSqBarrierLowerBound E ≤ R_max ^ 2) :=
  @scalarNormalizationMomentBarrier_bounds

/-! ## Concrete Numerical Consumers -/

theorem consumer_raw_fourth_order_noncontraction :
    ((rawFourthOrderMPF (-1) 1) ^ 2 = 1 + (4 / 9 : ℝ) * ((-1 : ℝ) - 1) ^ 2 ∧
      1 ≤ (rawFourthOrderMPF (-1) 1) ^ 2) ∧
      (rawFourthOrderGramCos (1 / 2) = 1 + 8 * (1 - (1 / 2 : ℝ)) / 9 ∧
        1 < rawFourthOrderGramCos (1 / 2)) ∧
      (strangPauliZCoeffDiff (3 / 5) (4 / 5) = (3 / 5 : ℝ) * (1 - 4 / 5) ∧
        0 < strangPauliZCoeffDiff (3 / 5) (4 / 5)) :=
  rawFourthOrderMPF_noncontraction_and_strang_witness
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_actual_oaa_word :
    (3 ≤ oaaWordDegree 2 ∧
      (5 / 3 : ℝ) < 2 * oaaWordDegree 2 / (314 / 100) ∧
      (5 / 3 : ℝ) < 4) ∧
      (oaaPaddingHalfWeight 4 (5 / 3) + (-oaaPaddingHalfWeight 4 (5 / 3)) = 0 ∧
        (5 / 3 : ℝ) + 2 * oaaPaddingHalfWeight 4 (5 / 3) = 4) ∧
      (((314 / 100 : ℝ) / 2) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) = 4 * (314 / 100 : ℝ) ^ 2 / 7 ∧
        4 * (314 / 100 : ℝ) ^ 2 / 7 < 16) ∧
      (oaaPolarPlusLipschitzError (1 / 8) = 6 * (1 / 8) ∧
        (1 / 2 < (1 / 8 : ℝ) → (2 : ℝ) < 4 * (1 / 8) ∧ 4 * (1 / 8 : ℝ) < 6 * (1 / 8))) :=
  actualAmplificationWord_six_factor_bound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold oaaWordDegree; norm_num)

theorem consumer_fixed_quadrature_simulation :
    6 * (4 : ℝ) * rawMPFStepBound 2 (1 / 4) 3 (1 / 384) 2 =
      6 * 2 * (1 : ℝ) ^ (2 + 1) * 3 / (4 : ℝ) ^ 2 + 6 * 4 * (1 / 384) ∧
      (6 * (2 : ℝ) * 1 ^ (2 + 1) * (1 / 3) / (4 : ℝ) ^ 2 ≤ (1 / 2) / 2 ∧
        amplifiedOuterErrorBound 2 1 (1 / 3) 4 2 (1 / 384) 2 ≤ 1 / 2) ∧
      ((1 / 2 : ℝ) / 2 ≤ 1 / 2 - 1 / 16 ∧
        pureStateNormalizedErrorBound (1 / 16) (1 / 2) ≤ (1 / 2) / 2 ∧
        pureStateNormalizedErrorBound (1 / 16) (1 / 2) < 1 / 2) :=
  fixedQuadratureAmplifiedSimulation_bounds 2 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_heterogeneous_schedule :
    ((2 : ℝ) ≤ minimaxNodeSchedule 10 2 ∧
      (2 : ℝ) * minimaxNodeSchedule 10 2 = 10 ∧
      (100 : ℝ) / 10 ^ 2 ≤ 1) ∧
      ((4 : ℝ) / 2 ^ 2) * (4 / 1) = 2 * 2 ∧
      (((2 : ℕ) : ℝ) * ((8 : ℝ) / 2 ^ 2) = 2 * 2 ∧
        ((2 : ℕ) : ℝ) * remainderTradeoff 8 2 2 2 = (((2 : ℕ) : ℝ) + 1) * 2 * 2) :=
  @heterogeneousScheduleOptimization_bounds 10 2 2 100 1 4 2 4 8 2 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_exact_pauli_profile :
    pauliOddCommutatorSum 2 1 1 2 = pauliProfileD 1 1 2 * (pauliProfileB 1 1 2) ^ 2 ∧
      (2 * (1 : ℝ) * 2 ≤ 1 ^ 2 + 2 ^ 2 ∧
        2 * (1 : ℝ) ^ 2 * 2 ^ 2 * (1 + 2) ^ 2 ≤ (1 ^ 2 + 2 ^ 2) ^ 3 ∧
        (pauliProfileD 1 1 2) ^ 2 ≤ pauliProfileB 1 1 2 / 2) ∧
      (pauliProfileB 1 1 2 ≤ 4 * (1 + 1 * 3) ^ 2 ∧
        (pauliRationalStepRadius (1 / 2) 1 1 3) ^ 2 * pauliProfileB 1 1 2 ≤ (1 / 2) ^ 2) ∧
      (0 ≤ pauliFirstOrderMomentProfile 1 1 2 4 ∧
        pauliFirstOrderMomentProfile 1 1 2 4 ≤
          pauliFirstOrderMomentProfile 1 1 2 4 / (1 - (1 / 2) ^ 2)) :=
  exactPauliCommutatorAndFiniteProfile_bounds 1 2
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem consumer_scalar_moment_barrier :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 ∧ (1 / 4 : ℝ) / 2 - 1 / 16 = 1 / 16) ∧
      ((1 / 4 : ℝ) ^ 2 / 2) * (4 / 1) = 8 * (1 / 16 : ℝ) ^ 2 * 4 / 1 ∧
      (0 < secondMomentBarrierLowerBound 1 (1 / 16) ∧
        secondMomentBarrierLowerBound 1 (1 / 16) ≤ 4) ∧
      (0 < radiusSqBarrierLowerBound (1 / 16) ∧
        radiusSqBarrierLowerBound (1 / 16) ≤ (2 : ℝ) ^ 2) :=
  scalarNormalizationMomentBarrier_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## Axiom Footprint Verification -/

#print axioms rawFourthOrderMPF_sq_identity
#print axioms rawFourthOrderGramCos_gt_one
#print axioms strangPauliZCoeffDiff_pos
#print axioms rawFourthOrderMPF_noncontraction_and_strang_witness
#print axioms oaaWordDegree_and_scale_gt_mass
#print axioms oaaPadding_cancellation_and_mass
#print axioms oaaDerivativeBound_sq_lt_sixteen
#print axioms actualAmplificationWord_six_factor_bound
#print axioms amplifiedNodeTelescoping_identity
#print axioms amplifiedSchedule_error_le_eps_sim
#print axioms pureStateOutputError_bounds
#print axioms fixedQuadratureAmplifiedSimulation_bounds
#print axioms coherentMinimaxSchedule_feasibility
#print axioms remainderTradeoff_stationary_value
#print axioms heterogeneousScheduleOptimization_bounds
#print axioms pauliOddCommutatorSum_eq_D_mul_B_pow
#print axioms pauliProfile_xy_and_D_sq_le_half_B
#print axioms pauliRationalStepRadius_t_z_le_theta_sq
#print axioms exactPauliCommutatorAndFiniteProfile_bounds
#print axioms momentBarrier_test_point_and_m2_bound
#print axioms scalarNormalizationMomentBarrier_bounds

end QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplifiedMPFProfileRegression

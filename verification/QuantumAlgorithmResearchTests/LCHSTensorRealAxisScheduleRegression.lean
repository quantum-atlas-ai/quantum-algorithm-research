import QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule
/-!
# Independent-Copy Tensor Volume Profile and Real-Axis Factorial/Commutator Schedules Regression Tests

This module provides independent `Prop` restatements, concrete numerical consumers, and
`#print axioms` checks for
`QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSTensorRealAxisScheduleRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule

/-! ## Section 1: Independent `Prop` Restatements -/

/-- Independent restatement of `tensorVolumeProfileTerm_properties`. -/
def TensorVolumeProfileTermPropertiesProp : Prop :=
  ∀ (N m l : ℕ) {β_2l d0 M0 h : ℝ},
    0 ≤ β_2l → 0 ≤ d0 → 0 ≤ M0 →
    0 ≤ tensorVolumeProfileTerm N m l β_2l d0 M0 h ∧
      (N < l → tensorVolumeProfileTerm N m l β_2l d0 M0 h = 0) ∧
      tensorVolumeProfileTerm N m m β_2l d0 M0 h =
        (Nat.choose N m : ℝ) * (β_2l * (d0 / 24) ^ m) * |h| ^ (3 * m)

theorem check_tensorVolumeProfileTerm_properties :
    TensorVolumeProfileTermPropertiesProp :=
  fun N m l {_ _ _ _} hβ hd hM =>
    tensorVolumeProfileTerm_properties N m l hβ hd hM

/-- Independent restatement of `criticalPath_product_and_linear_scales`. -/
def CriticalPathProductAndLinearScalesProp : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 2 ≤ m → ∀ c : ℝ,
    criticalPathProductScale n m c = c ^ (3 * m) ∧
      criticalPathLinearVolumeScale n m c = c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2)

theorem check_criticalPath_product_and_linear_scales :
    CriticalPathProductAndLinearScalesProp :=
  fun hn hm c => criticalPath_product_and_linear_scales hn hm c

/-- Independent restatement of `factorizedCopySimBound_nonneg_and_telescoping`. -/
def FactorizedCopySimBoundNonnegAndTelescopingProp : Prop :=
  ∀ (N : ℕ) {r : ℕ} (m : ℕ) {β2 T weightedProfileSum : ℝ},
    1 ≤ r → 0 ≤ β2 → 0 ≤ T → 0 ≤ weightedProfileSum →
    0 ≤ factorizedCopySimBound N r m β2 T weightedProfileSum ∧
      (N : ℝ) * (r : ℝ) *
        (6 * (β2 * (T / (r : ℝ)) ^ (2 * m + 1) * weightedProfileSum /
          (24 * (Nat.factorial (2 * m - 2) : ℝ)))) =
        factorizedCopySimBound N r m β2 T weightedProfileSum

theorem check_factorizedCopySimBound_nonneg_and_telescoping :
    FactorizedCopySimBoundNonnegAndTelescopingProp :=
  fun N {_} m {_ _ _} hr hβ hT hw =>
    factorizedCopySimBound_nonneg_and_telescoping N m hr hβ hT hw

/-- Independent restatement of `realAxis_factorial_schedule_bound`. -/
def RealAxisFactorialScheduleBoundProp : Prop :=
  ∀ {A_m h M_k T weightSum X η : ℝ} (p : ℕ) {r : ℕ},
    0 ≤ A_m → 0 ≤ M_k → 0 ≤ T → 0 ≤ X →
    0 < η → weightSum ≤ 16 → 0 < r →
    96 * (A_m + 1) * (T * X) ^ (p + 1) / ((Nat.factorial (p + 1) : ℝ) * η) ≤ (r : ℝ) ^ p →
    0 ≤ realAxisMPFBound A_m h M_k p ∧
      realAxisWeightedSimBound A_m T weightSum X p r ≤ η

theorem check_realAxis_factorial_schedule_bound :
    RealAxisFactorialScheduleBoundProp :=
  fun {_ _ _ _ _ _ _} p {_} hA hM hT hX hη hw hr h_depth =>
    realAxis_factorial_schedule_bound p hA hM hT hX hη hw hr h_depth

/-- Independent restatement of `global_commutator_certificate_ratio_identity`. -/
def GlobalCommutatorCertificateRatioIdentityProp : Prop :=
  ∀ {β2 A_m d t M : ℝ} {p : ℕ},
    2 ≤ p → 0 ≤ A_m → 0 < M →
    (Nat.factorial (p + 1) : ℝ) =
        ((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1) * (Nat.factorial (p - 2) : ℝ) ∧
      globalCommutatorMPFBound β2 d t M p =
        realAxisMPFBound A_m t M p * globalCertificateRatio β2 A_m d M p

theorem check_global_commutator_certificate_ratio_identity :
    GlobalCommutatorCertificateRatioIdentityProp :=
  fun hp hA hM => global_commutator_certificate_ratio_identity hp hA hM

/-- Independent restatement of `two_e_mul_cube_le_eight_pow`. -/
def TwoEMulCubeLeEightPowProp : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {e_val : ℝ}, e_val ≤ 3 →
    6 * m ^ 3 ≤ 8 ^ m ∧
      2 * e_val * (m : ℝ) ^ 3 ≤ (8 : ℝ) ^ m

theorem check_two_e_mul_cube_le_eight_pow :
    TwoEMulCubeLeEightPowProp :=
  two_e_mul_cube_le_eight_pow

/-- Independent restatement of `adaptive_commutator_profile_and_sim_bounds`. -/
def AdaptiveCommutatorProfileAndSimBoundsProp : Prop :=
  ∀ {ω R_G k_i X η : ℝ} (m : ℕ),
    0 ≤ ω → ω ≤ 1 → 1 ≤ R_G →
    |k_i| ≤ R_G → X = ω + 2 * R_G →
    0 < η → 2 * ω / η ≤ (2 : ℝ) ^ m →
    pauliCommutatorProfile ω k_i ≤ 12 * ω * R_G ^ 2 ∧
      12 * ω * R_G ^ 2 ≤ 3 * ω * X ^ 2 ∧
      adaptiveCommutatorSimMajorant ω m ≤ (3 / 4) * η ∧
      (3 / 4) * η < η ∧
      adaptiveCommutatorSimMajorant ω m < η

theorem check_adaptive_commutator_profile_and_sim_bounds :
    AdaptiveCommutatorProfileAndSimBoundsProp :=
  fun {_ _ _ _ _} m hω0 hω1 hRG hk hX hη h_two_m =>
    adaptive_commutator_profile_and_sim_bounds m hω0 hω1 hRG hk hX hη h_two_m

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete consumer for `tensorVolumeProfileTerm` at `N = 8, m = 2, β_2l = 1, d0 = 24, M0 = 1,
h = 1 / 2` and critical-path scales at `n = 2, m = 2, c = 1`. -/
theorem concrete_tensor_volume_and_critical_path :
    tensorVolumeProfileTerm 8 2 2 1 24 1 (1 / 2) = 7 / 16 ∧
      tensorVolumeProfileTerm 8 2 9 1 24 1 (1 / 2) = 0 ∧
      criticalPathProductScale 2 2 1 = 1 ∧
      criticalPathLinearVolumeScale 2 2 1 = 1 / 4 := by
  have h_prop := tensorVolumeProfileTerm_properties 8 2 9
    (h := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 24)
    (by norm_num : (0 : ℝ) ≤ 1)
  have h_crit := criticalPath_product_and_linear_scales
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) 1
  have h_choose : (Nat.choose 8 2 : ℝ) = 28 := by
    exact_mod_cast (by decide : Nat.choose 8 2 = 28)
  refine ⟨?_, h_prop.2.1 (by decide), by simpa using h_crit.1, ?_⟩
  · rw [h_prop.2.2, h_choose]
    norm_num
  · unfold criticalPathLinearVolumeScale; norm_num

/-- Concrete consumer for `globalCommutatorMPFBound`, `realAxisMPFBound`, and
`globalCertificateRatio` at `β2 = 1, A_m = 1, d = 24, t = 1, M = 2, p = 2`. -/
theorem concrete_real_axis_and_global_commutator_ratio :
    globalCommutatorMPFBound 1 24 1 2 2 = 1 ∧
      realAxisMPFBound 1 1 2 2 = 8 / 3 ∧
      globalCertificateRatio 1 1 24 2 2 = 3 / 8 ∧
      globalCommutatorMPFBound 1 24 1 2 2 =
        realAxisMPFBound 1 1 2 2 * globalCertificateRatio 1 1 24 2 2 := by
  have h_rat := (global_commutator_certificate_ratio_identity
    (β2 := 1) (d := 24) (t := 1)
    (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)).2
  have h_f0 : (Nat.factorial (2 - 2) : ℝ) = 1 := by
    exact_mod_cast (by decide : Nat.factorial 0 = 1)
  have h_f3 : (Nat.factorial (2 + 1) : ℝ) = 6 := by
    exact_mod_cast (by decide : Nat.factorial 3 = 6)
  refine ⟨?_, ?_, ?_, h_rat⟩
  · unfold globalCommutatorMPFBound; rw [h_f0]; norm_num
  · unfold realAxisMPFBound; rw [h_f3]; norm_num
  · unfold globalCertificateRatio; norm_num

/-- Concrete consumer for `two_e_mul_cube_le_eight_pow` at `m = 2` and adaptive commutator-order
simulation bounds at `ω = 1 / 4, R_G = 1, k_i = 1, X = 9 / 4, η = 1 / 2, m = 2`. -/
theorem concrete_adaptive_commutator_and_poly_exp :
    6 * 2 ^ 3 ≤ 8 ^ 2 ∧
      pauliCommutatorProfile (1 / 4) 1 = 9 / 4 ∧
      pauliCommutatorProfile (1 / 4) 1 ≤ 3 ∧
      adaptiveCommutatorSimMajorant (1 / 4) 2 = 3 / 32 ∧
      adaptiveCommutatorSimMajorant (1 / 4) 2 < 1 / 2 := by
  have h_adap := adaptive_commutator_profile_and_sim_bounds 2
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 1)
    (by norm_num : |(1 : ℝ)| ≤ 1)
    (by norm_num : (9 : ℝ) / 4 = 1 / 4 + 2 * 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 2 * ((1 : ℝ) / 4) / (1 / 2) ≤ (2 : ℝ) ^ 2)
  refine ⟨by decide, ?_, by linarith [h_adap.1], ?_, h_adap.2.2.2.2⟩
  · unfold pauliCommutatorProfile; norm_num
  · unfold adaptiveCommutatorSimMajorant; norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms check_tensorVolumeProfileTerm_properties
#print axioms check_criticalPath_product_and_linear_scales
#print axioms check_factorizedCopySimBound_nonneg_and_telescoping
#print axioms check_realAxis_factorial_schedule_bound
#print axioms check_global_commutator_certificate_ratio_identity
#print axioms check_two_e_mul_cube_le_eight_pow
#print axioms check_adaptive_commutator_profile_and_sim_bounds
#print axioms concrete_tensor_volume_and_critical_path
#print axioms concrete_real_axis_and_global_commutator_ratio
#print axioms concrete_adaptive_commutator_and_poly_exp

end QuantumAlgorithmResearchTests.LCHSTensorRealAxisScheduleRegression

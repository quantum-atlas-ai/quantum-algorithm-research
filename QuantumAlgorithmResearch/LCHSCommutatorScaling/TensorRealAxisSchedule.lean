import QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisScheduleModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Independent-Copy Tensor Volume Profile and Real-Axis Factorial/Commutator Schedules

This module proves the independent-copy tensor volume profile properties, the critical-path scale
separation (`N^m h^(3m) = c^(3m)` vs. `N h^(2m+1) = c^(2m+1) / n^(2m-2)`), the factorized local
amplification telescoping identity, the real-axis factorial schedule error guarantee, the global
double-commutator certificate ratio identity, the polynomial-exponential bound `2 e m³ ≤ 8^m`, and
the adaptive commutator-order simulation bounds from
`tensor_volume.tex`,
`real_axis_schedule.tex`,
and
`real_axis_commutator.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule

/-! ## Section 1: Independent-Copy Tensor Volume Profile & Factorized Amplification (`tensor_volume.tex`) -/

/-- Nonnegativity, vanishing for `N < l`, and top-order (`l = m`) product-defect identity for
`tensorVolumeProfileTerm` (`tensor_volume.tex`, Theorem `thm:tensor-volume-profile`,
Eq. `eq:tensor-volume-profile`, lines 31–38). -/
theorem tensorVolumeProfileTerm_properties
    (N m l : ℕ) {β_2l d0 M0 h : ℝ}
    (hβ : 0 ≤ β_2l) (hd : 0 ≤ d0) (hM : 0 ≤ M0) :
    0 ≤ tensorVolumeProfileTerm N m l β_2l d0 M0 h ∧
      (N < l → tensorVolumeProfileTerm N m l β_2l d0 M0 h = 0) ∧
      tensorVolumeProfileTerm N m m β_2l d0 M0 h =
        (Nat.choose N m : ℝ) * (β_2l * (d0 / 24) ^ m) * |h| ^ (3 * m) := by
  have h_nonneg : 0 ≤ tensorVolumeProfileTerm N m l β_2l d0 M0 h := by
    unfold tensorVolumeProfileTerm
    positivity
  have h_vanish : N < l → tensorVolumeProfileTerm N m l β_2l d0 M0 h = 0 := by
    intro h_lt
    unfold tensorVolumeProfileTerm
    rw [Nat.choose_eq_zero_of_lt h_lt]
    simp
  have h_top :
      tensorVolumeProfileTerm N m m β_2l d0 M0 h =
        (Nat.choose N m : ℝ) * (β_2l * (d0 / 24) ^ m) * |h| ^ (3 * m) := by
    unfold tensorVolumeProfileTerm
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      show 2 * m + m = 3 * m by omega]
  exact ⟨h_nonneg, h_vanish, h_top⟩

/-- Critical-path scale separation in Proposition `prop:tensor-volume-obstruction`
(`tensor_volume.tex`, lines 153–171):
along the rational critical curve `N = n^3` and `h = c / n` for `1 ≤ n` and `2 ≤ m`,
1. The top-order product scale `criticalPathProductScale n m c = N^m h^(3m)` equals `c^(3m)`,
   remaining constant as `n → ∞`.
2. The false linear-volume scale `criticalPathLinearVolumeScale n m c = N h^(2m+1)` equals
   `c^(2m+1) / n^(2m-2)`, decaying at rate `n^-(2m-2)`. -/
theorem criticalPath_product_and_linear_scales
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (c : ℝ) :
    criticalPathProductScale n m c = c ^ (3 * m) ∧
      criticalPathLinearVolumeScale n m c = c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2) := by
  unfold criticalPathProductScale criticalPathLinearVolumeScale
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_pow3m_ne : ((n : ℝ) ^ (3 * m)) ≠ 0 := by positivity
  have h_prod : ((n : ℝ) ^ 3) ^ m * (c / (n : ℝ)) ^ (3 * m) = c ^ (3 * m) := by
    rw [← pow_mul, div_pow]
    calc
      (n : ℝ) ^ (3 * m) * (c ^ (3 * m) / (n : ℝ) ^ (3 * m))
        = c ^ (3 * m) * ((n : ℝ) ^ (3 * m) / (n : ℝ) ^ (3 * m)) := by ring
      _ = c ^ (3 * m) * 1 := by rw [div_self hn_pow3m_ne]
      _ = c ^ (3 * m) := mul_one _
  have hm_split : 2 * m + 1 = 3 + (2 * m - 2) := by omega
  have hn_pow2m2_ne : (n : ℝ) ^ (2 * m - 2) ≠ 0 := by positivity
  have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := by positivity
  have h_lin :
      (n : ℝ) ^ 3 * (c / (n : ℝ)) ^ (2 * m + 1) = c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2) := by
    rw [div_pow]
    conv_lhs => rw [hm_split, pow_add (n : ℝ) 3 (2 * m - 2), ← hm_split]
    calc
      (n : ℝ) ^ 3 * (c ^ (2 * m + 1) / ((n : ℝ) ^ 3 * (n : ℝ) ^ (2 * m - 2)))
        = (c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2)) * ((n : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
      _ = (c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2)) * 1 := by rw [div_self hn3_ne]
      _ = c ^ (2 * m + 1) / (n : ℝ) ^ (2 * m - 2) := mul_one _
  exact ⟨h_prod, h_lin⟩

/-- Nonnegativity and `N r`-step telescoping identity for `factorizedCopySimBound`
(`tensor_volume.tex`, Proposition `prop:factorized-copy-amplification`,
Eq. `eq:factorized-copy-schedule`, lines 246–265). -/
theorem factorizedCopySimBound_nonneg_and_telescoping
    (N : ℕ) {r : ℕ} (m : ℕ) {β2 T weightedProfileSum : ℝ}
    (hr : 1 ≤ r) (hβ : 0 ≤ β2) (hT : 0 ≤ T) (hw : 0 ≤ weightedProfileSum) :
    0 ≤ factorizedCopySimBound N r m β2 T weightedProfileSum ∧
      (N : ℝ) * (r : ℝ) *
        (6 * (β2 * (T / (r : ℝ)) ^ (2 * m + 1) * weightedProfileSum /
          (24 * (Nat.factorial (2 * m - 2) : ℝ)))) =
        factorizedCopySimBound N r m β2 T weightedProfileSum := by
  have h_nonneg : 0 ≤ factorizedCopySimBound N r m β2 T weightedProfileSum := by
    unfold factorizedCopySimBound
    positivity
  unfold factorizedCopySimBound
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have h_eq :
      (N : ℝ) * (r : ℝ) *
        (6 * (β2 * (T / (r : ℝ)) ^ (2 * m + 1) * weightedProfileSum /
          (24 * (Nat.factorial (2 * m - 2) : ℝ)))) =
        (N : ℝ) * β2 * T ^ (2 * m + 1) * weightedProfileSum /
          (4 * (Nat.factorial (2 * m - 2) : ℝ) * (r : ℝ) ^ (2 * m)) := by
    rw [div_pow, pow_succ (r : ℝ) (2 * m)]
    calc
      (N : ℝ) * (r : ℝ) *
          (6 * (β2 * (T ^ (2 * m + 1) / ((r : ℝ) ^ (2 * m) * (r : ℝ))) * weightedProfileSum /
            (24 * (Nat.factorial (2 * m - 2) : ℝ))))
        = ((N : ℝ) * β2 * T ^ (2 * m + 1) * weightedProfileSum /
            (4 * (Nat.factorial (2 * m - 2) : ℝ) * (r : ℝ) ^ (2 * m))) *
            ((r : ℝ) / (r : ℝ)) := by ring
      _ = ((N : ℝ) * β2 * T ^ (2 * m + 1) * weightedProfileSum /
            (4 * (Nat.factorial (2 * m - 2) : ℝ) * (r : ℝ) ^ (2 * m))) * 1 := by
        rw [div_self hr_ne]
      _ = (N : ℝ) * β2 * T ^ (2 * m + 1) * weightedProfileSum /
            (4 * (Nat.factorial (2 * m - 2) : ℝ) * (r : ℝ) ^ (2 * m)) := mul_one _
  exact ⟨h_nonneg, h_eq⟩

/-! ## Section 2: Real-Axis Factorial MPF Remainder & Schedule (`real_axis_schedule.tex`) -/

/-- Nonnegativity of `realAxisMPFBound` and error guarantee `realAxisWeightedSimBound ≤ η` in
Proposition `prop:factorial-schedule` (`real_axis_schedule.tex`, lines 19 and 54–81). -/
theorem realAxis_factorial_schedule_bound
    {A_m h M_k T weightSum X η : ℝ} (p : ℕ) {r : ℕ}
    (hA : 0 ≤ A_m) (hM : 0 ≤ M_k) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hη : 0 < η) (hw : weightSum ≤ 16) (hr : 0 < r)
    (h_depth :
      96 * (A_m + 1) * (T * X) ^ (p + 1) / ((Nat.factorial (p + 1) : ℝ) * η) ≤ (r : ℝ) ^ p) :
    0 ≤ realAxisMPFBound A_m h M_k p ∧
      realAxisWeightedSimBound A_m T weightSum X p r ≤ η := by
  have h_mpf_nonneg : 0 ≤ realAxisMPFBound A_m h M_k p := by
    unfold realAxisMPFBound
    positivity
  unfold realAxisWeightedSimBound
  have h_fact_pos : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p + 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h_denom_pos : 0 < (Nat.factorial (p + 1) : ℝ) * (r : ℝ) ^ p := by positivity
  have h_depth_mul :
      96 * (A_m + 1) * (T * X) ^ (p + 1) ≤ (r : ℝ) ^ p * ((Nat.factorial (p + 1) : ℝ) * η) :=
    (div_le_iff₀ (by positivity : 0 < (Nat.factorial (p + 1) : ℝ) * η)).mp h_depth
  have h_num_le :
      6 * (A_m + 1) * T ^ (p + 1) * weightSum * X ^ (p + 1) ≤
        96 * (A_m + 1) * (T * X) ^ (p + 1) := by
    rw [mul_pow T X (p + 1)]
    have h_factor_nonneg : 0 ≤ 6 * (A_m + 1) * T ^ (p + 1) * X ^ (p + 1) := by positivity
    have h_mul := mul_le_mul_of_nonneg_left hw h_factor_nonneg
    linarith
  rw [div_le_iff₀ h_denom_pos]
  refine ⟨h_mpf_nonneg, ?_⟩
  linarith

/-! ## Section 3: Global Double-Commutator MPF Certificate & Adaptive Order (`real_axis_commutator.tex`) -/

/-- Factorial expansion `(p + 1)! = (p + 1) p (p - 1) (p - 2)!` for `2 ≤ p` and exact certificate
ratio identity `globalCommutatorMPFBound = realAxisMPFBound * globalCertificateRatio`
(`real_axis_commutator.tex`, Theorem `thm:global-commutator-mpf` and
Eq. `eq:global-certificate-ratio`, lines 25–27 and 119–124). -/
theorem global_commutator_certificate_ratio_identity
    {β2 A_m d t M : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hA : 0 ≤ A_m) (hM : 0 < M) :
    (Nat.factorial (p + 1) : ℝ) =
        ((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1) * (Nat.factorial (p - 2) : ℝ) ∧
      globalCommutatorMPFBound β2 d t M p =
        realAxisMPFBound A_m t M p * globalCertificateRatio β2 A_m d M p := by
  have hp_eq : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
  have h_fact_nat :
      Nat.factorial (p + 1) = (p + 1) * (p * ((p - 1) * Nat.factorial (p - 2))) := by
    have h1 : p + 1 = (p - 2) + 3 := by omega
    have h2 : p - 1 = (p - 2) + 1 := by omega
    rw [h1, h2]
    conv_lhs => rw [show (p - 2) + 3 = ((p - 2) + 2) + 1 by omega, Nat.factorial_succ]
    conv_lhs => rw [show (p - 2) + 2 = ((p - 2) + 1) + 1 by omega, Nat.factorial_succ]
    conv_lhs => rw [Nat.factorial_succ]
    rw [← hp_eq, ← h1]
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
  have h_fact_real :
      (Nat.factorial (p + 1) : ℝ) =
        ((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1) * (Nat.factorial (p - 2) : ℝ) := by
    have h_cast :
        (Nat.factorial (p + 1) : ℝ) =
          ((p : ℝ) + 1) * ((p : ℝ) * (((p - 1 : ℕ) : ℝ) * (Nat.factorial (p - 2) : ℝ))) := by
      exact_mod_cast h_fact_nat
    rw [h_cast, hp1_cast]
    ring
  unfold globalCommutatorMPFBound realAxisMPFBound globalCertificateRatio
  have hA_ne : A_m + 1 ≠ 0 := by linarith
  have hM3_ne : M ^ 3 ≠ 0 := by positivity
  have hp_prod_ne : ((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1) ≠ 0 := by
    have hp_R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h_p1 : 0 < (p : ℝ) - 1 := by linarith
    positivity
  have hM_split : M ^ (p + 1) = M ^ (p - 2) * M ^ 3 := by
    rw [← pow_add, show (p - 2) + 3 = p + 1 by omega]
  have h_ratio_eq :
      β2 * d * |t| ^ (p + 1) * M ^ (p - 2) / (24 * (Nat.factorial (p - 2) : ℝ)) =
        ((A_m + 1) * (|t| * M) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) *
          ((β2 / (A_m + 1)) * (d / M ^ 3) * (((p : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) / 24)) := by
    have h_step1 :
        β2 * d * |t| ^ (p + 1) * M ^ (p - 2) / (24 * (Nat.factorial (p - 2) : ℝ)) =
          (β2 * d * |t| ^ (p + 1) * M ^ (p - 2) / (24 * (Nat.factorial (p - 2) : ℝ))) *
            ((A_m + 1) / (A_m + 1)) * (M ^ 3 / M ^ 3) *
            ((((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1)) /
              (((p : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1))) := by
      rw [div_self hA_ne, div_self hM3_ne, div_self hp_prod_ne]
      ring
    rw [h_step1, mul_pow |t| M (p + 1), hM_split, h_fact_real]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  exact ⟨h_fact_real, h_ratio_eq⟩

/-- Elementary polynomial-exponential inequality `6 m³ ≤ 8^m` (and `2 e m³ ≤ 8^m` for `e ≤ 3`)
for all `1 ≤ m` (`real_axis_commutator.tex`, proof of Proposition `prop:adaptive-commutator-order`,
lines 205–207). -/
theorem two_e_mul_cube_le_eight_pow
    {m : ℕ} (hm : 1 ≤ m) {e_val : ℝ} (he : e_val ≤ 3) :
    6 * m ^ 3 ≤ 8 ^ m ∧
      2 * e_val * (m : ℝ) ^ 3 ≤ (8 : ℝ) ^ m := by
  have h_nat : ∀ k : ℕ, 6 * (k + 1) ^ 3 ≤ 8 ^ (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ j ih =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hj2 : (j + 1) ^ 2 ≤ (j + 1) ^ 3 :=
        Nat.pow_le_pow_right hj1 (by decide : 2 ≤ 3)
      have hj3 : j + 1 ≤ (j + 1) ^ 3 := by
        simpa using Nat.pow_le_pow_right hj1 (by decide : 1 ≤ 3)
      have hj4 : 1 ≤ (j + 1) ^ 3 :=
        Nat.one_le_pow 3 (j + 1) hj1
      have h_cube_step : (j + 2) ^ 3 ≤ 8 * (j + 1) ^ 3 := by
        have h_expand :
            (j + 2) ^ 3 = (j + 1) ^ 3 + 3 * (j + 1) ^ 2 + 3 * (j + 1) + 1 := by
          ring
        omega
      calc
        6 * (j + 2) ^ 3 ≤ 6 * (8 * (j + 1) ^ 3) := Nat.mul_le_mul_left 6 h_cube_step
        _ = 8 * (6 * (j + 1) ^ 3) := by ring
        _ ≤ 8 * 8 ^ (j + 1) := Nat.mul_le_mul_left 8 ih
        _ = 8 ^ (j + 2) := (pow_succ' 8 (j + 1)).symm
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have h_six : 6 * m ^ 3 ≤ 8 ^ m := by
    rw [hm_eq]
    exact h_nat (m - 1)
  have h_six_R : 6 * (m : ℝ) ^ 3 ≤ (8 : ℝ) ^ m := by exact_mod_cast h_six
  have hm3_nonneg : 0 ≤ (m : ℝ) ^ 3 := by positivity
  have h_two_e : 2 * e_val * (m : ℝ) ^ 3 ≤ 6 * (m : ℝ) ^ 3 := by
    nlinarith
  exact ⟨h_six, le_trans h_two_e h_six_R⟩

/-- Rational Pauli double-commutator profile bound `d_i ≤ 12 ω R_G² ≤ 3 ω X²` and adaptive
commutator simulation error bound `(3 / 2) ω 2⁻ᵐ ≤ (3 / 4) η < η` in
Proposition `prop:adaptive-commutator-order` (`real_axis_commutator.tex`, lines 193–211). -/
theorem adaptive_commutator_profile_and_sim_bounds
    {ω R_G k_i X η : ℝ} (m : ℕ)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hRG : 1 ≤ R_G)
    (hk : |k_i| ≤ R_G) (hX : X = ω + 2 * R_G)
    (hη : 0 < η) (h_two_m : 2 * ω / η ≤ (2 : ℝ) ^ m) :
    pauliCommutatorProfile ω k_i ≤ 12 * ω * R_G ^ 2 ∧
      12 * ω * R_G ^ 2 ≤ 3 * ω * X ^ 2 ∧
      adaptiveCommutatorSimMajorant ω m ≤ (3 / 4) * η ∧
      (3 / 4) * η < η ∧
      adaptiveCommutatorSimMajorant ω m < η := by
  unfold pauliCommutatorProfile adaptiveCommutatorSimMajorant
  have hk0 : 0 ≤ |k_i| := abs_nonneg k_i
  have hk_le_sq : |k_i| ≤ R_G ^ 2 := by
    nlinarith
  have hk_sq : k_i ^ 2 ≤ R_G ^ 2 := by
    have h_abs_sq : |k_i| ^ 2 ≤ R_G ^ 2 := by nlinarith
    rwa [sq_abs] at h_abs_sq
  have hω_sq_le : ω ^ 2 ≤ ω := by
    nlinarith
  have h_term1 : 4 * ω ^ 2 * |k_i| ≤ 4 * ω * R_G ^ 2 := by
    have h1 : 4 * ω ^ 2 * |k_i| ≤ 4 * ω * |k_i| :=
      mul_le_mul_of_nonneg_right (by linarith) hk0
    have h2 : 4 * ω * |k_i| ≤ 4 * ω * R_G ^ 2 :=
      mul_le_mul_of_nonneg_left hk_le_sq (by positivity)
    exact le_trans h1 h2
  have h_term2 : 8 * ω * k_i ^ 2 ≤ 8 * ω * R_G ^ 2 :=
    mul_le_mul_of_nonneg_left hk_sq (by positivity)
  have h_prof1 : 4 * ω ^ 2 * |k_i| + 8 * ω * k_i ^ 2 ≤ 12 * ω * R_G ^ 2 := by
    linarith
  have h_prof2 : 12 * ω * R_G ^ 2 ≤ 3 * ω * X ^ 2 := by
    rw [hX]
    have h_X_sq : 4 * R_G ^ 2 ≤ (ω + 2 * R_G) ^ 2 := by
      nlinarith
    have h_mul := mul_le_mul_of_nonneg_left h_X_sq (by positivity : 0 ≤ 3 * ω)
    linarith
  have h_two_mul : 2 * ω ≤ (2 : ℝ) ^ m * η :=
    (div_le_iff₀ hη).mp h_two_m
  have h_two_cancel : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h_omega_pow : ω * (2 : ℝ)⁻¹ ^ m ≤ η / 2 := by
    have h_scaled :
        (2 * ω) * (2 : ℝ)⁻¹ ^ m ≤ ((2 : ℝ) ^ m * η) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right h_two_mul (by positivity)
    have h_rhs : ((2 : ℝ) ^ m * η) * (2 : ℝ)⁻¹ ^ m = η := by
      calc
        ((2 : ℝ) ^ m * η) * (2 : ℝ)⁻¹ ^ m = ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * η := by ring
        _ = 1 * η := by rw [h_two_cancel]
        _ = η := one_mul η
    linarith
  refine ⟨h_prof1, h_prof2, by linarith, by linarith, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule

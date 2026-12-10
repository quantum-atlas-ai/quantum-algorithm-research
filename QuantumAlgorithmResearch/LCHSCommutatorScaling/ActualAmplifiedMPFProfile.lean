import QuantumAlgorithmResearch.LCHSCommutatorScaling.ActualAmplifiedMPFProfileModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Actual OAA Amplification Word, Fixed-Quadrature Simulation, Pauli Commutator Profile, and Moment Barrier

This module formalizes Sections 1–6 of
`mpf-route.tex` (lines 65–570):
1. Raw 4th-order MPF non-contraction (`eq:noncontract`, lines 87–110)
2. Actual OAA amplification word (`lem:actual`, `eq:six`, `eq:poly`, lines 112–182)
3. Fixed-quadrature simulation after actual amplification (`thm:quad`, `eq:raw`, `eq:outer`,
   `eq:schedule`, lines 183–280)
4. Heterogeneous schedule optimization (`prop:minimax`, `eq:serial`, lines 281–353)
5. Exact Pauli commutators and finite rational MPF profile (`prop:profile`, `thm:finite`,
   `eq:even`, `eq:odd`, `eq:rho`, `eq:finite`, lines 354–503)
6. Exact scalar normalization moment barrier (`prop:momentbarrier`, lines 504–570)
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Raw Fourth-Order MPF Non-Contraction (`mpf-route.tex`, Section 1) -/

/-- Algebraic Gram identity `((4 v_2 - v_1) / 3)² = 1 + (4 / 9) (v_1 - v_2)² ≥ 1` when
`v_1² = v_2² = 1` (`mpf-route.tex`, Eq. `eq:noncontract`, line 90). -/
theorem rawFourthOrderMPF_sq_identity
    {v1 v2 : ℝ} (hv1 : v1 ^ 2 = 1) (hv2 : v2 ^ 2 = 1) :
    (rawFourthOrderMPF v1 v2) ^ 2 = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 ∧
      1 ≤ (rawFourthOrderMPF v1 v2) ^ 2 := by
  unfold rawFourthOrderMPF
  have h_eq : ((4 * v2 - v1) / 3) ^ 2 = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 := by
    calc
      ((4 * v2 - v1) / 3) ^ 2
        = (16 * v2 ^ 2 + v1 ^ 2 - 8 * v1 * v2) / 9 := by ring
      _ = (16 * 1 + 1 - 8 * v1 * v2) / 9 := by rw [hv1, hv2]
      _ = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 - (4 / 9 : ℝ) * (v1 ^ 2 + v2 ^ 2 - 2) := by ring
      _ = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 := by rw [hv1, hv2]; ring
  have h_ge : 1 ≤ ((4 * v2 - v1) / 3) ^ 2 := by
    rw [h_eq]
    linarith [sq_nonneg (v1 - v2)]
  exact ⟨h_eq, h_ge⟩

/-- Inner-product Gram expansion `(16 + 1 - 8 cos φ) / 9 = 1 + 8 (1 - cos φ) / 9 > 1` whenever
`cos φ < 1` (`mpf-route.tex`, Eq. `eq:noncontract`, line 90). -/
theorem rawFourthOrderGramCos_gt_one
    {cos_phi : ℝ} (hcos : cos_phi < 1) :
    rawFourthOrderGramCos cos_phi = 1 + 8 * (1 - cos_phi) / 9 ∧
      1 < rawFourthOrderGramCos cos_phi := by
  unfold rawFourthOrderGramCos
  refine ⟨by ring, by linarith⟩

/-- Strang witness `i Z` coefficient difference `sin h - cos h sin h = sin h (1 - cos h) > 0` for
`sin h > 0` and `cos h < 1` (`mpf-route.tex`, lines 105–107). -/
theorem strangPauliZCoeffDiff_pos
    {sin_h cos_h : ℝ} (hsin : 0 < sin_h) (hcos : cos_h < 1) :
    strangPauliZCoeffDiff sin_h cos_h = sin_h * (1 - cos_h) ∧
      0 < strangPauliZCoeffDiff sin_h cos_h := by
  unfold strangPauliZCoeffDiff
  have h_pos : 0 < sin_h * (1 - cos_h) := mul_pos hsin (by linarith)
  refine ⟨by ring, by linarith⟩

/-- **Main Theorem 1 (Section 1 — Raw 4th-Order MPF Non-Contraction & Strang Witness)**:
Combines the Gram square identity `((4 v_2 - v_1) / 3)² = 1 + (4 / 9) (v_1 - v_2)²`, strict
non-contraction `(16 + 1 - 8 cos φ) / 9 > 1` for `cos φ < 1`, and the Strang `H = 2 X, L = I - Z`
coefficient witness `sin h - cos h sin h > 0` (`mpf-route.tex`, lines 87–110). -/
theorem rawFourthOrderMPF_noncontraction_and_strang_witness
    {v1 v2 cos_phi sin_h cos_h : ℝ}
    (hv1 : v1 ^ 2 = 1) (hv2 : v2 ^ 2 = 1)
    (hcos_phi : cos_phi < 1)
    (hsin : 0 < sin_h) (hcos_h : cos_h < 1) :
    ((rawFourthOrderMPF v1 v2) ^ 2 = 1 + (4 / 9 : ℝ) * (v1 - v2) ^ 2 ∧
      1 ≤ (rawFourthOrderMPF v1 v2) ^ 2) ∧
      (rawFourthOrderGramCos cos_phi = 1 + 8 * (1 - cos_phi) / 9 ∧
        1 < rawFourthOrderGramCos cos_phi) ∧
      (strangPauliZCoeffDiff sin_h cos_h = sin_h * (1 - cos_h) ∧
        0 < strangPauliZCoeffDiff sin_h cos_h) :=
  ⟨rawFourthOrderMPF_sq_identity hv1 hv2,
    rawFourthOrderGramCos_gt_one hcos_phi,
    strangPauliZCoeffDiff_pos hsin hcos_h⟩

/-! ## Section 2: Actual Amplification Word (`mpf-route.tex`, Section 2, Lemma `lem:actual`) -/

/-- For `1 ≤ A ≤ q`, `0 < π < 4`, and `s ≥ 2 d / π` (`d = 2 q + 1`), we have `d ≥ 3` and
`s ≥ 2 d / π > A` (`mpf-route.tex`, lines 128–132). -/
theorem oaaWordDegree_and_scale_gt_mass
    {q : ℕ} {A pi_val s : ℝ}
    (hA1 : 1 ≤ A) (hAq : A ≤ (q : ℝ))
    (hpi0 : 0 < pi_val) (hpi4 : pi_val < 4)
    (hs : 2 * oaaWordDegree q / pi_val ≤ s) :
    3 ≤ oaaWordDegree q ∧
      A < 2 * oaaWordDegree q / pi_val ∧
      A < s := by
  unfold oaaWordDegree at *
  have hd : 3 ≤ 2 * (q : ℝ) + 1 := by linarith
  have h_mul : A * pi_val < 2 * (2 * (q : ℝ) + 1) := by nlinarith
  have hA_lt_div : A < 2 * (2 * (q : ℝ) + 1) / pi_val := (lt_div_iff₀ hpi0).mpr h_mul
  exact ⟨hd, hA_lt_div, lt_of_lt_of_le hA_lt_div hs⟩

/-- Cancelling LCU identity padding `((s - A) / 2) + (-((s - A) / 2)) = 0` and padded coefficient
mass `A + 2 · ((s - A) / 2) = s` (`mpf-route.tex`, lines 132–135). -/
theorem oaaPadding_cancellation_and_mass (s A : ℝ) :
    oaaPaddingHalfWeight s A + (-oaaPaddingHalfWeight s A) = 0 ∧
      A + 2 * oaaPaddingHalfWeight s A = s := by
  unfold oaaPaddingHalfWeight
  refine ⟨by ring, by ring⟩

/-- Squared derivative bound `(π / 2)² / (1 - (3 / 4)²) = 4 π² / 7 < 16` (`2 π / √7 < 4`) on
`[1 / 2, 3 / 2]` when `0 < π < 16 / 5` (`mpf-route.tex`, lines 163–168). -/
theorem oaaDerivativeBound_sq_lt_sixteen
    {pi_val : ℝ} (hpi0 : 0 < pi_val) (hpi : pi_val < 16 / 5) :
    1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 ∧
      (pi_val / 2) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) = 4 * pi_val ^ 2 / 7 ∧
      4 * pi_val ^ 2 / 7 < 16 := by
  have h_pi_sq : pi_val ^ 2 < (16 / 5 : ℝ) ^ 2 := by nlinarith
  refine ⟨by norm_num, by ring, by linarith⟩

/-- **Main Theorem 2 (Section 2 — Lemma `lem:actual` Actual OAA Amplification Word)**:
Combines the degree and padding scale bound `s ≥ 2 d / π > A`, cancelling padding identities,
squared derivative bound `4 π² / 7 < 16`, and the 6-factor error bound `4 η + 2 η = 6 η` (with
`2 < 4 η < 6 η` when `η > 1 / 2`) (`mpf-route.tex`, lines 114–176). -/
theorem actualAmplificationWord_six_factor_bound
    {q : ℕ} {A pi_val s η : ℝ}
    (hA1 : 1 ≤ A) (hAq : A ≤ (q : ℝ))
    (hpi0 : 0 < pi_val) (hpi : pi_val < 16 / 5)
    (hs : 2 * oaaWordDegree q / pi_val ≤ s) :
    (3 ≤ oaaWordDegree q ∧
      A < 2 * oaaWordDegree q / pi_val ∧
      A < s) ∧
      (oaaPaddingHalfWeight s A + (-oaaPaddingHalfWeight s A) = 0 ∧
        A + 2 * oaaPaddingHalfWeight s A = s) ∧
      ((pi_val / 2) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) = 4 * pi_val ^ 2 / 7 ∧
        4 * pi_val ^ 2 / 7 < 16) ∧
      (oaaPolarPlusLipschitzError η = 6 * η ∧
        (1 / 2 < η → (2 : ℝ) < 4 * η ∧ 4 * η < 6 * η)) := by
  have h_deg := oaaWordDegree_and_scale_gt_mass hA1 hAq hpi0 (by linarith) hs
  have h_pad := oaaPadding_cancellation_and_mass s A
  have h_deriv := oaaDerivativeBound_sq_lt_sixteen hpi0 hpi
  unfold oaaPolarPlusLipschitzError
  refine ⟨h_deg, h_pad, ⟨h_deriv.2.1, h_deriv.2.2⟩, ⟨by ring, fun h_half => ⟨by linarith, by linarith⟩⟩⟩

/-! ## Section 3: Fixed-Quadrature Simulation After Actual Amplification (`mpf-route.tex`, Section 3) -/

/-- Nodewise `r`-step telescoping identity
`6 r (C_m Δ^(p + 1) Φ_i + R_m(δ)) = 6 C_m T^(p + 1) Φ_i / r^p + 6 r R_m(δ)` for `Δ = T / r`
(`mpf-route.tex`, Theorem `thm:quad`, lines 212–235). -/
theorem amplifiedNodeTelescoping_identity
    (C_m Φ_i R_m_delta : ℝ) {Δ T r : ℝ} (p : ℕ)
    (hr : 0 < r) (hΔ : Δ = T / r) :
    6 * r * rawMPFStepBound C_m Δ Φ_i R_m_delta p =
      6 * C_m * T ^ (p + 1) * Φ_i / r ^ p + 6 * r * R_m_delta := by
  unfold rawMPFStepBound
  rw [hΔ, div_pow, pow_succ r p]
  have hr_ne : r ≠ 0 := ne_of_gt hr
  calc
    6 * r * (C_m * (T ^ (p + 1) / (r ^ p * r)) * Φ_i + R_m_delta)
      = (6 * C_m * T ^ (p + 1) * Φ_i / r ^ p) * (r / r) + 6 * r * R_m_delta := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = (6 * C_m * T ^ (p + 1) * Φ_i / r ^ p) * 1 + 6 * r * R_m_delta := by
      rw [div_self hr_ne]
    _ = 6 * C_m * T ^ (p + 1) * Φ_i / r ^ p + 6 * r * R_m_delta := by ring

/-- Sufficient schedule bound: when `12 C_m T^(p + 1) Λ / ε_sim ≤ r^p` and
`6 r α_Q R_m(δ) ≤ ε_sim / 2`, the total unnormalized outer LCU error is at most `ε_sim`
(`mpf-route.tex`, lines 243–250). -/
theorem amplifiedSchedule_error_le_eps_sim
    {C_m T Λ r α_Q R_m_delta ε_sim : ℝ} {p : ℕ}
    (hr : 0 < r) (hε : 0 < ε_sim)
    (h_step : 12 * C_m * T ^ (p + 1) * Λ / ε_sim ≤ r ^ p)
    (h_rem : 6 * r * α_Q * R_m_delta ≤ ε_sim / 2) :
    6 * C_m * T ^ (p + 1) * Λ / r ^ p ≤ ε_sim / 2 ∧
      amplifiedOuterErrorBound C_m T Λ r α_Q R_m_delta p ≤ ε_sim := by
  unfold amplifiedOuterErrorBound
  have hrp : 0 < r ^ p := pow_pos hr p
  have h_mul : 12 * C_m * T ^ (p + 1) * Λ ≤ r ^ p * ε_sim := (div_le_iff₀ hε).mp h_step
  have h_first : 6 * C_m * T ^ (p + 1) * Λ / r ^ p ≤ ε_sim / 2 := by
    rw [div_le_iff₀ hrp]
    linarith
  exact ⟨h_first, by linarith⟩

/-- Pure-state output norm and normalized error bounds: when `e ≤ ε_state τ / 4` and `ε_state ≤ 1`,
we have `τ - e ≥ τ / 2` and `2 e / τ ≤ ε_state / 2 ≤ ε_state` (`mpf-route.tex`, lines 265–273). -/
theorem pureStateOutputError_bounds
    {e τ ε_state : ℝ}
    (hτ : 0 < τ) (hε0 : 0 < ε_state) (hε1 : ε_state ≤ 1) (he : e ≤ ε_state * τ / 4) :
    τ / 2 ≤ τ - e ∧
      pureStateNormalizedErrorBound e τ ≤ ε_state / 2 ∧
      ε_state / 2 < ε_state ∧
      pureStateNormalizedErrorBound e τ < ε_state := by
  unfold pureStateNormalizedErrorBound
  have he_tau : e ≤ τ / 4 := by
    have h_mul := mul_le_mul_of_nonneg_right hε1 (le_of_lt hτ)
    linarith
  have h_norm : 2 * e / τ ≤ ε_state / 2 := by
    rw [div_le_iff₀ hτ]
    linarith
  refine ⟨by linarith, h_norm, by linarith, by linarith⟩

/-- **Main Theorem 3 (Section 3 — Theorem `thm:quad` Fixed-Quadrature Amplified Simulation)**:
Combines the `r`-step telescoping identity, the sufficient schedule bound `≤ ε_sim`, and the
pure-state output error budget (`mpf-route.tex`, lines 183–280). -/
theorem fixedQuadratureAmplifiedSimulation_bounds
    (C_m Φ_i : ℝ) {Δ T Λ r α_Q R_m_delta ε_sim e τ ε_state : ℝ} (p : ℕ)
    (hr : 0 < r) (hΔ : Δ = T / r)
    (hε_sim : 0 < ε_sim)
    (h_step : 12 * C_m * T ^ (p + 1) * Λ / ε_sim ≤ r ^ p)
    (h_rem : 6 * r * α_Q * R_m_delta ≤ ε_sim / 2)
    (hτ : 0 < τ) (hε0 : 0 < ε_state) (hε1 : ε_state ≤ 1) (he : e ≤ ε_state * τ / 4) :
    6 * r * rawMPFStepBound C_m Δ Φ_i R_m_delta p =
      6 * C_m * T ^ (p + 1) * Φ_i / r ^ p + 6 * r * R_m_delta ∧
      (6 * C_m * T ^ (p + 1) * Λ / r ^ p ≤ ε_sim / 2 ∧
        amplifiedOuterErrorBound C_m T Λ r α_Q R_m_delta p ≤ ε_sim) ∧
      (τ / 2 ≤ τ - e ∧
        pureStateNormalizedErrorBound e τ ≤ ε_state / 2 ∧
        pureStateNormalizedErrorBound e τ < ε_state) := by
  have h_tele := amplifiedNodeTelescoping_identity C_m Φ_i R_m_delta p hr hΔ
  have h_sched := amplifiedSchedule_error_le_eps_sim hr hε_sim h_step h_rem
  have h_state := pureStateOutputError_bounds hτ hε0 hε1 he
  exact ⟨h_tele, h_sched, ⟨h_state.1, h_state.2.1, h_state.2.2.2⟩⟩

/-! ## Section 4: Heterogeneous Schedule Optimization (`mpf-route.tex`, Section 4) -/

/-- Coherent minimax schedule feasibility: for `r_j = D_* / d_j` with `D_* ≥ d_j ℓ_j` and
`D_*^p ≥ (∑_j b_j d_j^p) / ε`, we have `r_j ≥ ℓ_j`, `d_j r_j = D_*`, and
`(∑_j b_j d_j^p) / D_*^p ≤ ε` (`mpf-route.tex`, Proposition `prop:minimax`, lines 293–313). -/
theorem coherentMinimaxSchedule_feasibility
    {D_star d_j l_j sum_b_d_pow ε : ℝ} {p : ℕ}
    (hd : 0 < d_j) (hD : 0 < D_star)
    (hl : d_j * l_j ≤ D_star)
    (hε : 0 < ε) (h_sum : sum_b_d_pow / ε ≤ D_star ^ p) :
    l_j ≤ minimaxNodeSchedule D_star d_j ∧
      d_j * minimaxNodeSchedule D_star d_j = D_star ∧
      sum_b_d_pow / D_star ^ p ≤ ε := by
  unfold minimaxNodeSchedule
  have hd_ne : d_j ≠ 0 := ne_of_gt hd
  have hl_le : l_j ≤ D_star / d_j := (le_div_iff₀ hd).mpr (by linarith)
  have h_eq : d_j * (D_star / d_j) = D_star := mul_div_cancel₀ D_star hd_ne
  have hDp : 0 < D_star ^ p := pow_pos hD p
  have h_sum_mul : sum_b_d_pow ≤ D_star ^ p * ε := (div_le_iff₀ hε).mp h_sum
  have h_err : sum_b_d_pow / D_star ^ p ≤ ε := (div_le_iff₀ hDp).mpr (by linarith)
  exact ⟨hl_le, h_eq, h_err⟩

/-- Stationary-point balance `p (b / (r^0)^p) = h r^0` and stationary objective value
`p g(r^0) = (p + 1) h r^0` for `g(r) = b r^(-p) + h r` when `p b = h (r^0)^(p + 1)`
(`mpf-route.tex`, lines 336–343). -/
theorem remainderTradeoff_stationary_value
    {b r0 h : ℝ} (p : ℕ)
    (hr0 : 0 < r0) (h_stat : (p : ℝ) * b = h * r0 ^ (p + 1)) :
    (p : ℝ) * (b / r0 ^ p) = h * r0 ∧
      (p : ℝ) * remainderTradeoff b r0 h p = ((p : ℝ) + 1) * h * r0 := by
  unfold remainderTradeoff
  have hrp_pos : 0 < r0 ^ p := pow_pos hr0 p
  have h_term : (p : ℝ) * (b / r0 ^ p) = h * r0 := by
    rw [← mul_div_assoc, div_eq_iff (ne_of_gt hrp_pos)]
    calc
      (p : ℝ) * b = h * r0 ^ (p + 1) := h_stat
      _ = h * r0 * r0 ^ p := by rw [pow_succ]; ring
  refine ⟨h_term, by linarith⟩

/-- **Main Theorem 4 (Section 4 — Proposition `prop:minimax`, Serial Schedule & Remainder Trade-off)**:
Combines coherent minimax schedule feasibility, the serial Hölder balance relation
`(b_j / r_j^p) * (S / ε) = d_j * r_j` when `r_j^(p + 1) = (S / ε) ^ ((p + 1)/p)`-scaled
(`b_j * (S / ε) = d_j * r_j ^ (p + 1)`), and the remainder trade-off stationary value
(`mpf-route.tex`, lines 281–353). -/
theorem heterogeneousScheduleOptimization_bounds
    {D_star d_j l_j sum_b_d_pow ε b_j r_j S b r0 h : ℝ} (p : ℕ)
    (hd : 0 < d_j) (hD : 0 < D_star)
    (hl : d_j * l_j ≤ D_star)
    (hε : 0 < ε) (h_sum : sum_b_d_pow / ε ≤ D_star ^ p)
    (hr_j : 0 < r_j) (h_serial : b_j * (S / ε) = d_j * r_j ^ (p + 1))
    (hr0 : 0 < r0) (h_stat : (p : ℝ) * b = h * r0 ^ (p + 1)) :
    (l_j ≤ minimaxNodeSchedule D_star d_j ∧
      d_j * minimaxNodeSchedule D_star d_j = D_star ∧
      sum_b_d_pow / D_star ^ p ≤ ε) ∧
      (b_j / r_j ^ p) * (S / ε) = d_j * r_j ∧
      ((p : ℝ) * (b / r0 ^ p) = h * r0 ∧
        (p : ℝ) * remainderTradeoff b r0 h p = ((p : ℝ) + 1) * h * r0) := by
  have h_minimax := coherentMinimaxSchedule_feasibility hd hD hl hε h_sum
  have hrjp_pos : 0 < r_j ^ p := pow_pos hr_j p
  have h_ser_eq : (b_j / r_j ^ p) * (S / ε) = d_j * r_j := by
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hrjp_pos)]
    calc
      b_j * (S / ε) = d_j * r_j ^ (p + 1) := h_serial
      _ = d_j * r_j * r_j ^ p := by rw [pow_succ]; ring
  have h_rem := remainderTradeoff_stationary_value p hr0 h_stat
  exact ⟨h_minimax, h_ser_eq, h_rem⟩

/-! ## Section 5: Exact Pauli Commutators & Finite MPF Profile (`mpf-route.tex`, Section 5) -/

/-- Odd right-nested Pauli commutator identity `S_{2r + 1}(z) = D(z) B(z)^r` for `r ≥ 1` and
`ω² + a² z² > 0` (`mpf-route.tex`, Proposition `prop:profile`, Eq. `eq:odd`, lines 373–374). -/
theorem pauliOddCommutatorSum_eq_D_mul_B_pow
    {r : ℕ} {ω a z : ℝ}
    (hr : 1 ≤ r) (h_denom : 0 < ω ^ 2 + a ^ 2 * z ^ 2) :
    pauliOddCommutatorSum r ω a z = pauliProfileD ω a z * (pauliProfileB ω a z) ^ r := by
  unfold pauliOddCommutatorSum pauliProfileD pauliProfileB
  have h_ne : ω ^ 2 + a ^ 2 * z ^ 2 ≠ 0 := ne_of_gt h_denom
  have h_pow :
      (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ r =
        (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ (r - 1) * (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [h_pow]
  calc
    8 * a * ω * z * (ω + a * z) * (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ (r - 1)
      = 8 * a * ω * z * (ω + a * z) * (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ (r - 1) * 1 :=
      (mul_one _).symm
    _ = 8 * a * ω * z * (ω + a * z) * (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ (r - 1) *
          ((ω ^ 2 + a ^ 2 * z ^ 2) / (ω ^ 2 + a ^ 2 * z ^ 2)) := by
      rw [div_self h_ne]
    _ = 2 * a * ω * z * (ω + a * z) / (ω ^ 2 + a ^ 2 * z ^ 2) *
          ((4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ^ (r - 1) * (4 * (ω ^ 2 + a ^ 2 * z ^ 2))) := by
      ring

/-- Homogeneous polynomial inequalities `2 x y ≤ x² + y²`, `2 x² y² (x + y)² ≤ (x² + y²)³`,
and resulting profile inequality `D(z)² ≤ B(z) / 2` (`mpf-route.tex`, lines 385–387 and 452–454). -/
theorem pauliProfile_xy_and_D_sq_le_half_B
    (x y : ℝ) {ω a z : ℝ} (h_denom : 0 < ω ^ 2 + a ^ 2 * z ^ 2) :
    2 * x * y ≤ x ^ 2 + y ^ 2 ∧
      2 * x ^ 2 * y ^ 2 * (x + y) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 3 ∧
      (pauliProfileD ω a z) ^ 2 ≤ pauliProfileB ω a z / 2 := by
  have h_amgm : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
    linarith [sq_nonneg (x - y)]
  have h_cubic : ∀ u v : ℝ, 2 * u ^ 2 * v ^ 2 * (u + v) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 3 := by
    intro u v
    have h1 : 4 * (u * v) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
      have h_id : (u ^ 2 + v ^ 2) ^ 2 - 4 * (u * v) ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by ring
      linarith [sq_nonneg (u ^ 2 - v ^ 2)]
    have h2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      have h_id : 2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2 := by ring
      linarith [sq_nonneg (u - v)]
    have h_prod :
        4 * (u * v) ^ 2 * (u + v) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 2 * (2 * (u ^ 2 + v ^ 2)) :=
      mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    linarith [show 4 * (u * v) ^ 2 * (u + v) ^ 2 = 2 * (2 * u ^ 2 * v ^ 2 * (u + v) ^ 2) by ring,
      show (u ^ 2 + v ^ 2) ^ 2 * (2 * (u ^ 2 + v ^ 2)) = 2 * (u ^ 2 + v ^ 2) ^ 3 by ring]
  unfold pauliProfileD pauliProfileB
  have h_D_sq :
      (2 * a * ω * z * (ω + a * z) / (ω ^ 2 + a ^ 2 * z ^ 2)) ^ 2 ≤
        4 * (ω ^ 2 + a ^ 2 * z ^ 2) / 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h_inst := h_cubic ω (a * z)
    linarith [show (2 * a * ω * z * (ω + a * z)) ^ 2 =
        2 * (2 * ω ^ 2 * (a * z) ^ 2 * (ω + a * z) ^ 2) by ring,
      show 4 * (ω ^ 2 + a ^ 2 * z ^ 2) / 2 * (ω ^ 2 + a ^ 2 * z ^ 2) ^ 2 =
        2 * (ω ^ 2 + (a * z) ^ 2) ^ 3 by ring]
  exact ⟨h_amgm, h_cubic x y, h_D_sq⟩

/-- Rational step certificate bound: for `0 ≤ z ≤ R_Q`, `a, ω ≥ 0`, and `ω + a R_Q > 0`,
`B(z) ≤ 4 (ω + a R_Q)²` and `t_z = ρ_rat² B(z) ≤ θ²` (`mpf-route.tex`, lines 395–398 and 489–492). -/
theorem pauliRationalStepRadius_t_z_le_theta_sq
    (θ : ℝ) {ω a z R_Q : ℝ}
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hz : 0 ≤ z) (hzR : z ≤ R_Q)
    (h_sum : 0 < ω + a * R_Q) :
    pauliProfileB ω a z ≤ 4 * (ω + a * R_Q) ^ 2 ∧
      (pauliRationalStepRadius θ ω a R_Q) ^ 2 * pauliProfileB ω a z ≤ θ ^ 2 := by
  unfold pauliProfileB pauliRationalStepRadius
  have haz_nonneg : 0 ≤ a * z := mul_nonneg ha hz
  have haz_le : a * z ≤ a * R_Q := mul_le_mul_of_nonneg_left hzR ha
  have haz_sq : (a * z) ^ 2 ≤ (a * R_Q) ^ 2 :=
    pow_le_pow_left₀ haz_nonneg haz_le 2
  have hωaR : 0 ≤ ω * (a * R_Q) := mul_nonneg hω (le_trans haz_nonneg haz_le)
  have hB_le : 4 * (ω ^ 2 + a ^ 2 * z ^ 2) ≤ 4 * (ω + a * R_Q) ^ 2 := by
    nlinarith
  have h_prod_le :
      (θ / (2 * (ω + a * R_Q))) ^ 2 * (4 * (ω ^ 2 + a ^ 2 * z ^ 2)) ≤
        (θ / (2 * (ω + a * R_Q))) ^ 2 * (4 * (ω + a * R_Q) ^ 2) :=
    mul_le_mul_of_nonneg_left hB_le (sq_nonneg _)
  have h_rhs_eq : (θ / (2 * (ω + a * R_Q))) ^ 2 * (4 * (ω + a * R_Q) ^ 2) = θ ^ 2 := by
    have h_2sum_ne : (2 * (ω + a * R_Q)) ^ 2 ≠ 0 := by positivity
    calc
      (θ / (2 * (ω + a * R_Q))) ^ 2 * (4 * (ω + a * R_Q) ^ 2)
        = θ ^ 2 * ((2 * (ω + a * R_Q)) ^ 2 / (2 * (ω + a * R_Q)) ^ 2) := by
        rw [div_pow]
        ring
      _ = θ ^ 2 * 1 := by rw [div_self h_2sum_ne]
      _ = θ ^ 2 := mul_one _
  exact ⟨hB_le, h_rhs_eq ▸ h_prod_le⟩

/-- **Main Theorem 5 (Section 5 — Proposition `prop:profile` & Theorem `thm:finite`)**:
Combines the odd Pauli commutator recurrence `S_{2r + 1}(z) = D(z) B(z)^r`, the homogeneous
cubic inequality and `D(z)² ≤ B(z) / 2`, the rational step certificate bound
`t_z = ρ_rat² B(z) ≤ θ²`, and the first-order (`m = 1`) moment profile sandwich
`8 a ω (ω M_1 + a M_2) ≤ 8 a ω (ω M_1 + a M_2) / (1 - θ²)` (`mpf-route.tex`, lines 354–503). -/
theorem exactPauliCommutatorAndFiniteProfile_bounds
    {r : ℕ} (x y : ℝ) {θ ω a z R_Q M_1 M_2 : ℝ}
    (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hz : 0 ≤ z) (hzR : z ≤ R_Q)
    (h_denom : 0 < ω ^ 2 + a ^ 2 * z ^ 2)
    (h_sum : 0 < ω + a * R_Q)
    (hM1 : 0 ≤ M_1) (hM2 : 0 ≤ M_2)
    (hθ_sq : θ ^ 2 < 1) :
    pauliOddCommutatorSum r ω a z = pauliProfileD ω a z * (pauliProfileB ω a z) ^ r ∧
      (2 * x * y ≤ x ^ 2 + y ^ 2 ∧
        2 * x ^ 2 * y ^ 2 * (x + y) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 3 ∧
        (pauliProfileD ω a z) ^ 2 ≤ pauliProfileB ω a z / 2) ∧
      (pauliProfileB ω a z ≤ 4 * (ω + a * R_Q) ^ 2 ∧
        (pauliRationalStepRadius θ ω a R_Q) ^ 2 * pauliProfileB ω a z ≤ θ ^ 2) ∧
      (0 ≤ pauliFirstOrderMomentProfile a ω M_1 M_2 ∧
        pauliFirstOrderMomentProfile a ω M_1 M_2 ≤
          pauliFirstOrderMomentProfile a ω M_1 M_2 / (1 - θ ^ 2)) := by
  have h_odd := pauliOddCommutatorSum_eq_D_mul_B_pow hr h_denom
  have h_xy := pauliProfile_xy_and_D_sq_le_half_B x y h_denom
  have h_rho := pauliRationalStepRadius_t_z_le_theta_sq θ ha hω hz hzR h_sum
  unfold pauliFirstOrderMomentProfile
  have h_prof_nonneg : 0 ≤ 8 * a * ω * (ω * M_1 + a * M_2) := by positivity
  have h_one_sub_pos : 0 < 1 - θ ^ 2 := by linarith
  have h_one_sub_le : 1 - θ ^ 2 ≤ 1 := by linarith [sq_nonneg θ]
  have h_prof_le :
      8 * a * ω * (ω * M_1 + a * M_2) ≤
        8 * a * ω * (ω * M_1 + a * M_2) / (1 - θ ^ 2) := by
    rw [le_div_iff₀ h_one_sub_pos]
    have h_mul := mul_le_mul_of_nonneg_left h_one_sub_le h_prof_nonneg
    linarith
  exact ⟨h_odd, h_xy, h_rho, ⟨h_prof_nonneg, h_prof_le⟩⟩

/-! ## Section 6: Exact Scalar Normalization Moment Barrier (`mpf-route.tex`, Section 6) -/

/-- Second-moment lower bound `M_2 ≥ α / (8 E)` at `x = 4 E ∈ (0, 1]` when `0 < E ≤ 1 / 4` and
`E ≤ (x² / 2) (M_2 / α)` (`mpf-route.tex`, Proposition `prop:momentbarrier`, lines 547–553). -/
theorem momentBarrier_test_point_and_m2_bound
    {α E x M_2 : ℝ}
    (hα : 0 < α) (hE0 : 0 < E) (hE1 : E ≤ 1 / 4)
    (hx : x = 4 * E)
    (h_quad : E ≤ (x ^ 2 / 2) * (M_2 / α)) :
    0 < x ∧ x ≤ 1 ∧ x / 2 - E = E ∧
      (x ^ 2 / 2) * (M_2 / α) = 8 * E ^ 2 * M_2 / α ∧
      0 < secondMomentBarrierLowerBound α E ∧
      secondMomentBarrierLowerBound α E ≤ M_2 := by
  unfold secondMomentBarrierLowerBound
  have h_rhs_eq : (x ^ 2 / 2) * (M_2 / α) = 8 * E ^ 2 * M_2 / α := by
    rw [hx]
    ring
  have h_E_le : E ≤ 8 * E ^ 2 * M_2 / α := h_rhs_eq ▸ h_quad
  have h_cleared : E * α ≤ 8 * E ^ 2 * M_2 := (le_div_iff₀ hα).mp h_E_le
  have h_alpha_le : α ≤ M_2 * (8 * E) := by
    nlinarith
  have h_m2_lb : α / (8 * E) ≤ M_2 :=
    (div_le_iff₀ (by positivity : 0 < 8 * E)).mpr h_alpha_le
  refine ⟨by linarith, by linarith, by linarith, h_rhs_eq, by positivity, h_m2_lb⟩

/-- **Main Theorem 6 (Section 6 — Proposition `prop:momentbarrier` Scalar Normalization Moment Barrier)**:
For `0 < α`, `0 < E ≤ 1 / 4`, `x = 4 E`, `E ≤ (x² / 2) (M_2 / α)`, and `M_2 ≤ α R_max²`:
1. `0 < x ≤ 1` and `x / 2 - E = E`,
2. `(x² / 2) (M_2 / α) = 8 E² M_2 / α`,
3. `0 < α / (8 E) ≤ M_2`,
4. `0 < 1 / (8 E) ≤ R_max²` (`mpf-route.tex`, lines 519–559). -/
theorem scalarNormalizationMomentBarrier_bounds
    {α E x M_2 R_max : ℝ}
    (hα : 0 < α) (hE0 : 0 < E) (hE1 : E ≤ 1 / 4)
    (hx : x = 4 * E)
    (h_quad : E ≤ (x ^ 2 / 2) * (M_2 / α))
    (hR : M_2 ≤ α * R_max ^ 2) :
    (0 < x ∧ x ≤ 1 ∧ x / 2 - E = E) ∧
      (x ^ 2 / 2) * (M_2 / α) = 8 * E ^ 2 * M_2 / α ∧
      (0 < secondMomentBarrierLowerBound α E ∧
        secondMomentBarrierLowerBound α E ≤ M_2) ∧
      (0 < radiusSqBarrierLowerBound E ∧
        radiusSqBarrierLowerBound E ≤ R_max ^ 2) := by
  have h_m2 := momentBarrier_test_point_and_m2_bound hα hE0 hE1 hx h_quad
  unfold radiusSqBarrierLowerBound
  have h_chain : α / (8 * E) ≤ α * R_max ^ 2 := le_trans h_m2.2.2.2.2.2 hR
  have h_cleared : α ≤ α * R_max ^ 2 * (8 * E) :=
    (div_le_iff₀ (by positivity : 0 < 8 * E)).mp h_chain
  have h_one_le : 1 ≤ R_max ^ 2 * (8 * E) := by
    nlinarith
  have h_rad_lb : 1 / (8 * E) ≤ R_max ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < 8 * E)).mpr h_one_le
  exact ⟨⟨h_m2.1, h_m2.2.1, h_m2.2.2.1⟩, h_m2.2.2.2.1,
    ⟨h_m2.2.2.2.2.1, h_m2.2.2.2.2.2⟩,
    ⟨by positivity, h_rad_lb⟩⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

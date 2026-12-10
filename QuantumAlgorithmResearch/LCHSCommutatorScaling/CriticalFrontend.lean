import QuantumAlgorithmResearch.LCHSCommutatorScaling.CriticalFrontendModel
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Critical-Window Rational Front End ($|a^2 - \omega^2| t^2 \le 1$) — Theorems

This module proves the substantive statements of Section `sec:critical-frontend`
(`critical_frontend.tex`):
1. Critical-window propagator radius and ideal coefficient mass bounds
   (Lemma `critical:exact-propagator` and Proposition `critical:bit-cost`).
2. Factorial tail bound, dyadic rounding error, coefficient mass bounds, and finite-gate
   successful-block error budget (Lemma `critical:coefficient-error` and Eq. `critical:block-error`).
3. Unreduced 5-register integer Horner step positivity invariants and exact rational
   Horner recurrences (Lemma `critical:horner-correct`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Critical-Window Propagator Radius & Ideal Mass Bounds -/

/-- For `0 ≤ a` and `0 ≤ ω`, the schedule envelope satisfies `1 ≤ criticalEnvelopeH a ω t`. -/
theorem one_le_criticalEnvelopeH {a ω : ℝ} (t : ℝ) (ha : 0 ≤ a) (hω : 0 ≤ ω) :
    1 ≤ criticalEnvelopeH a ω t := by
  unfold criticalEnvelopeH
  have h : 0 ≤ (a + ω) * |t| := mul_nonneg (by linarith) (abs_nonneg t)
  linarith

/-- For `0 ≤ a` and `0 ≤ ω`, the schedule radius satisfies `4 ≤ criticalScheduleRadius a ω t`. -/
theorem four_le_criticalScheduleRadius {a ω : ℝ} (t : ℝ) (ha : 0 ≤ a) (hω : 0 ≤ ω) :
    4 ≤ criticalScheduleRadius a ω t := by
  unfold criticalScheduleRadius
  linarith [one_le_criticalEnvelopeH t ha hω]

/-- Lemma `critical:exact-propagator` (Eq. `critical:rough-bounds`):
for `0 ≤ a`, `0 ≤ ω`, and `|d| ≤ 2 * a * |t|`,
`1 ≤ sharpGramRadius d ≤ 1 + 4 * a * |t| ≤ criticalScheduleRadius a ω t`. -/
theorem critical_radius_rough_bounds {a ω t d : ℝ}
    (_ha : 0 ≤ a) (hω : 0 ≤ ω) (hd : |d| ≤ 2 * a * |t|) :
    1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ≤ 1 + 4 * a * |t| ∧
    1 + 4 * a * |t| ≤ criticalScheduleRadius a ω t := by
  refine ⟨sharpGramRadius_ge_one d, ?_, ?_⟩
  · linarith [sharpGramRadius_le_one_add_two_abs d]
  · unfold criticalScheduleRadius criticalEnvelopeH
    have hωt : 0 ≤ ω * |t| := mul_nonneg hω (abs_nonneg t)
    linarith

/-- Lemma `critical:exact-propagator` (line 52):
when `c ^ 2 + h ^ 2 - d ^ 2 = 1`, `|c| ≤ 2`, `|S| ≤ 2`, `h = ω * t * S`, `d = a * t * S`,
the ideal `ℓ₁` mass `|c| + |h| + |d|` is bounded above by both `2 * criticalEnvelopeH a ω t`
and `(3 / 2) * sharpGramRadius d`. -/
theorem critical_ideal_mass_bounds {a ω t c h d S : ℝ}
    (ha : 0 ≤ a) (hω : 0 ≤ ω)
    (hhyp : c ^ 2 + h ^ 2 - d ^ 2 = 1)
    (hc : |c| ≤ 2) (hS : |S| ≤ 2)
    (hh : h = ω * t * S) (hd : d = a * t * S) :
    |c| + |h| + |d| ≤ 2 * criticalEnvelopeH a ω t ∧
    |c| + |h| + |d| ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
  refine ⟨?_, idealCoefficientMass_le_three_halves_sharpGramRadius c h d hhyp⟩
  have hh_abs : |h| ≤ 2 * (ω * |t|) := by
    rw [hh, abs_mul, abs_mul, abs_of_nonneg hω]
    exact (mul_le_mul_of_nonneg_left hS (mul_nonneg hω (abs_nonneg t))).trans_eq (by ring)
  have hd_abs : |d| ≤ 2 * (a * |t|) := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hS (mul_nonneg ha (abs_nonneg t))).trans_eq (by ring)
  unfold criticalEnvelopeH
  linarith

/-- Proposition `critical:bit-cost` (`critical_frontend.tex`, lines 293–300):
on the tested domain `(ω * |t|) ^ 2 ≤ (a * |t|) ^ 2 + 1` with `4 / 5 ≤ S` and `d = a * t * S`,
the schedule envelope satisfies `criticalEnvelopeH a ω t ≤ (5 / 2) * sharpGramRadius d`. -/
theorem critical_envelope_le_five_halves_radius {a ω t d S : ℝ}
    (ha : 0 ≤ a) (hω : 0 ≤ ω)
    (hdom : (ω * |t|) ^ 2 ≤ (a * |t|) ^ 2 + 1)
    (hS : (4 / 5 : ℝ) ≤ S)
    (hd : d = a * t * S) :
    criticalEnvelopeH a ω t ≤ (5 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
  have hx : 0 ≤ a * |t| := mul_nonneg ha (abs_nonneg t)
  have hy : 0 ≤ ω * |t| := mul_nonneg hω (abs_nonneg t)
  have hy_le : ω * |t| ≤ a * |t| + 1 := by
    have hsq : (ω * |t|) ^ 2 ≤ (a * |t| + 1) ^ 2 := by nlinarith
    nlinarith
  have hS_pos : 0 ≤ S := by linarith
  have hd_abs : (4 / 5 : ℝ) * (a * |t|) ≤ |d| := by
    rw [hd, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hS_pos]
    calc
      (4 / 5 : ℝ) * (a * |t|) = (a * |t|) * (4 / 5 : ℝ) := by ring
      _ ≤ (a * |t|) * S := mul_le_mul_of_nonneg_left hS hx
  have hR := one_add_abs_le_sharpGramRadius d
  unfold criticalEnvelopeH
  linarith

/-! ## Section 2: Factorial Tail, Coefficient Error, Mass & Block Error Bounds -/

/-- Even factorial lower bound `2 ^ (N + 1) ≤ (2 * N + 2)!` (`critical_frontend.tex`, line 124). -/
theorem two_pow_succ_le_even_factorial :
    ∀ N : ℕ, 2 ^ (N + 1) ≤ (2 * N + 2).factorial
  | 0 => by decide
  | N + 1 => by
    have ih := two_pow_succ_le_even_factorial N
    have h_step : 2 * (N + 1) + 2 = 2 * N + 2 + 2 := by omega
    rw [h_step, Nat.factorial_succ, Nat.factorial_succ]
    have h_pos : 2 ≤ (2 * N + 2 + 2) * (2 * N + 2 + 1) := by nlinarith
    calc
      2 ^ (N + 1 + 1) = 2 * 2 ^ (N + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ ((2 * N + 2 + 2) * (2 * N + 2 + 1)) * (2 * N + 2).factorial :=
        Nat.mul_le_mul h_pos ih
      _ = (2 * N + 2 + 2) * ((2 * N + 2 + 1) * (2 * N + 2).factorial) :=
        Nat.mul_assoc _ _ _

/-- Truncated series tail bound `criticalTailBound N = 2 / (2 * N + 2)! ≤ 2^{-N}`
(`critical_frontend.tex`, line 119). -/
theorem criticalTailBound_le_two_inv_pow (N : ℕ) :
    criticalTailBound N ≤ (2 : ℝ)⁻¹ ^ N := by
  unfold criticalTailBound
  have hfac : (2 : ℝ) ^ (N + 1) ≤ ((2 * N + 2).factorial : ℝ) := by
    exact_mod_cast two_pow_succ_le_even_factorial N
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
  have h_div : (2 : ℝ) / ((2 * N + 2).factorial : ℝ) ≤ (2 : ℝ) / (2 : ℝ) ^ (N + 1) :=
    div_le_div_of_nonneg_left (by norm_num) hpow_pos hfac
  have h_eq : (2 : ℝ) / (2 : ℝ) ^ (N + 1) = (2 : ℝ)⁻¹ ^ N := by
    rw [pow_succ', ← div_div, div_self (by norm_num : (2 : ℝ) ≠ 0), inv_pow, one_div]
  exact h_div.trans_eq h_eq

/-- Lemma `critical:coefficient-error` (Eqs. `critical:delta` and `critical:mass`):
under the schedule bound `16 * R_c * H / ε₀ ≤ 2 ^ p_c` and rounding bound
`δ ≤ criticalRoundedError H p_c`, we have `δ ≤ ε₀ / (8 * R_c) < 1 / 8`, `7 / 8 < β`,
`β ≤ R_c + 1`, and `β ≤ 2 * sharpGramRadius d`. -/
theorem critical_coefficient_error_and_mass_bounds {a ω t d δ β ε₀ : ℝ} {p_c : ℕ}
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hp_c : 16 * criticalScheduleRadius a ω t * criticalEnvelopeH a ω t / ε₀ ≤ (2 : ℝ) ^ p_c)
    (hδ : δ ≤ criticalRoundedError (criticalEnvelopeH a ω t) p_c)
    (hβ_low : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d - δ ≤ β)
    (hβ_R : β ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d + δ)
    (hβ_H : β ≤ 2 * criticalEnvelopeH a ω t + δ) :
    δ ≤ ε₀ / (8 * criticalScheduleRadius a ω t) ∧
    ε₀ / (8 * criticalScheduleRadius a ω t) < 1 / 8 ∧
    (7 / 8 : ℝ) < β ∧
    β ≤ criticalScheduleRadius a ω t + 1 ∧
    β ≤ 2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
  set H := criticalEnvelopeH a ω t
  set R_c := criticalScheduleRadius a ω t
  have hH1 : 1 ≤ H := one_le_criticalEnvelopeH t ha hω
  have hRc4 : 4 ≤ R_c := four_le_criticalScheduleRadius t ha hω
  have hRc_pos : 0 < R_c := by linarith
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_c := by positivity
  have h_inv_eq : (2 : ℝ)⁻¹ ^ p_c * (2 : ℝ) ^ p_c = 1 := by
    rw [inv_pow, inv_mul_cancel₀ h2p_pos.ne']
  have h_mul : 16 * R_c * H ≤ (2 : ℝ) ^ p_c * ε₀ :=
    (div_le_iff₀ hε₀).mp hp_c
  have h_round : criticalRoundedError H p_c ≤ ε₀ / (8 * R_c) := by
    unfold criticalRoundedError
    rw [le_div_iff₀ (by positivity : 0 < 8 * R_c)]
    have h_scale :
        (2 * H * (2 : ℝ)⁻¹ ^ p_c) * (8 * R_c) * (2 : ℝ) ^ p_c ≤ ε₀ * (2 : ℝ) ^ p_c := by
      calc
        (2 * H * (2 : ℝ)⁻¹ ^ p_c) * (8 * R_c) * (2 : ℝ) ^ p_c
          = (16 * R_c * H) * ((2 : ℝ)⁻¹ ^ p_c * (2 : ℝ) ^ p_c) := by ring
        _ = 16 * R_c * H := by rw [h_inv_eq, mul_one]
        _ ≤ (2 : ℝ) ^ p_c * ε₀ := h_mul
        _ = ε₀ * (2 : ℝ) ^ p_c := by ring
    exact le_of_mul_le_mul_right h_scale h2p_pos
  have hδ_le : δ ≤ ε₀ / (8 * R_c) := hδ.trans h_round
  have h_lt_eighth : ε₀ / (8 * R_c) < 1 / 8 := by
    rw [div_lt_div_iff₀ (by positivity : 0 < 8 * R_c) (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hR_ge_one : 1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := sharpGramRadius_ge_one d
  have hRc_eq : R_c = 4 * H := rfl
  refine ⟨hδ_le, h_lt_eighth, by linarith, by linarith, by linarith⟩

/-- Successful-block error bound (Eq. `critical:block-error`):
when `δ ≤ ε₀ / (8 * R_c)`, `0 ≤ β ≤ R_c + 1`, `sharpGramRadius d ≤ R_c`, and
`1024 * R_c * (R_c + 1) / ε₀ ≤ 2 ^ b_c`, we have
`criticalBlockError δ β b_c ≤ ε₀ / (4 * R_c)` and
`sharpGramRadius d * criticalBlockError δ β b_c ≤ ε₀ / 4`. -/
theorem critical_block_error_bound {a ω t d δ β ε₀ : ℝ} {b_c : ℕ}
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hε₀ : 0 < ε₀)
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε₀ / (8 * criticalScheduleRadius a ω t))
    (hβ0 : 0 ≤ β)
    (hβ : β ≤ criticalScheduleRadius a ω t + 1)
    (hR_le : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d ≤ criticalScheduleRadius a ω t)
    (hb_c : 1024 * criticalScheduleRadius a ω t * (criticalScheduleRadius a ω t + 1) / ε₀ ≤
      (2 : ℝ) ^ b_c) :
    criticalBlockError δ β b_c ≤ ε₀ / (4 * criticalScheduleRadius a ω t) ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d * criticalBlockError δ β b_c ≤ ε₀ / 4 := by
  set R_c := criticalScheduleRadius a ω t
  have hRc4 : 4 ≤ R_c := four_le_criticalScheduleRadius t ha hω
  have hRc_pos : 0 < R_c := by linarith
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b_c := by positivity
  have h_inv_eq : (2 : ℝ)⁻¹ ^ b_c * (2 : ℝ) ^ b_c = 1 := by
    rw [inv_pow, inv_mul_cancel₀ h2b_pos.ne']
  have h_mul : 1024 * R_c * (R_c + 1) ≤ (2 : ℝ) ^ b_c * ε₀ :=
    (div_le_iff₀ hε₀).mp hb_c
  have h_rot : 128 * β * (2 : ℝ)⁻¹ ^ b_c ≤ ε₀ / (8 * R_c) := by
    have h_beta_le : 128 * β * (2 : ℝ)⁻¹ ^ b_c ≤ 128 * (R_c + 1) * (2 : ℝ)⁻¹ ^ b_c := by
      have h128 : 128 * β ≤ 128 * (R_c + 1) := by linarith
      exact mul_le_mul_of_nonneg_right h128 (by positivity)
    have h_rc_le : 128 * (R_c + 1) * (2 : ℝ)⁻¹ ^ b_c ≤ ε₀ / (8 * R_c) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * R_c)]
      have h_scale :
          (128 * (R_c + 1) * (2 : ℝ)⁻¹ ^ b_c) * (8 * R_c) * (2 : ℝ) ^ b_c ≤
            ε₀ * (2 : ℝ) ^ b_c := by
        calc
          (128 * (R_c + 1) * (2 : ℝ)⁻¹ ^ b_c) * (8 * R_c) * (2 : ℝ) ^ b_c
            = (1024 * R_c * (R_c + 1)) * ((2 : ℝ)⁻¹ ^ b_c * (2 : ℝ) ^ b_c) := by ring
          _ = 1024 * R_c * (R_c + 1) := by rw [h_inv_eq, mul_one]
          _ ≤ (2 : ℝ) ^ b_c * ε₀ := h_mul
          _ = ε₀ * (2 : ℝ) ^ b_c := by ring
      exact le_of_mul_le_mul_right h_scale h2b_pos
    exact h_beta_le.trans h_rc_le
  have h_quarter : ε₀ / (8 * R_c) + ε₀ / (8 * R_c) = ε₀ / (4 * R_c) := by
    have h8 : (8 : ℝ) * R_c = 2 * (4 * R_c) := by ring
    rw [h8, ← div_div, ← div_div]
    ring
  have h_err_le : criticalBlockError δ β b_c ≤ ε₀ / (4 * R_c) := by
    unfold criticalBlockError
    linarith
  have h_err_nonneg : 0 ≤ criticalBlockError δ β b_c := by
    unfold criticalBlockError
    positivity
  refine ⟨h_err_le, ?_⟩
  calc
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d * criticalBlockError δ β b_c
      ≤ R_c * (ε₀ / (4 * R_c)) :=
        mul_le_mul hR_le h_err_le h_err_nonneg hRc_pos.le
    _ = (R_c / R_c) * (ε₀ / 4) := by ring
    _ = ε₀ / 4 := by rw [div_self hRc_pos.ne', one_mul]

/-! ## Section 3: Unreduced Integer Horner Step & Positivity Invariant -/

/-- Positivity of `E_*`, `O_*`, and `J` in `criticalHornerInit N`. -/
theorem criticalHornerInit_pos (N : ℕ) :
    0 < (criticalHornerInit N).E_star ∧
    0 < (criticalHornerInit N).O_star ∧
    0 < (criticalHornerInit N).J := by
  unfold criticalHornerInit
  dsimp only
  refine ⟨?_, by decide, by decide⟩
  omega

/-- Positivity preservation of `E_*`, `O_*`, and `J` across `criticalHornerStep` when `0 < D_u`
(Lemma `critical:horner-correct`, line 223). -/
theorem criticalHornerStep_pos {A_u D_u : ℤ} {j : ℕ} {st : CriticalHornerState}
    (hD : 0 < D_u)
    (hst : 0 < st.E_star ∧ 0 < st.O_star ∧ 0 < st.J) :
    0 < (criticalHornerStep A_u D_u j st).E_star ∧
    0 < (criticalHornerStep A_u D_u j st).O_star ∧
    0 < (criticalHornerStep A_u D_u j st).J := by
  unfold criticalHornerStep
  dsimp only
  have hj1 : (0 : ℤ) < (2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1) := by positivity
  have hj2 : (0 : ℤ) < (2 * (j : ℤ) + 3) * (2 * (j : ℤ) + 2) := by positivity
  exact ⟨mul_pos hj1 hst.1, mul_pos hj2 hst.2.1, mul_pos hD hst.2.2⟩

/-- Exact rational Horner recurrence of `criticalHornerStep` for both `V / J` and `Z / J`
(`critical_frontend.tex`, line 220: `V' / J' = (A_u / D_u) * (V / J) + E_*'` and
`Z' / J' = (A_u / D_u) * (Z / J) + O_*'`). -/
theorem criticalHornerStep_rational_recurrence {A_u D_u : ℤ} (j : ℕ)
    (st : CriticalHornerState) (hD : D_u ≠ 0) (hJ : st.J ≠ 0) :
    let st' := criticalHornerStep A_u D_u j st
    (st'.V : ℚ) / (st'.J : ℚ) =
      ((A_u : ℚ) / (D_u : ℚ)) * ((st.V : ℚ) / (st.J : ℚ)) + (st'.E_star : ℚ) ∧
    (st'.Z : ℚ) / (st'.J : ℚ) =
      ((A_u : ℚ) / (D_u : ℚ)) * ((st.Z : ℚ) / (st.J : ℚ)) + (st'.O_star : ℚ) := by
  have hD_q : (D_u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hJ_q : (st.J : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hJ
  dsimp only [criticalHornerStep]
  push_cast
  constructor
  · field_simp [hD_q, hJ_q]
  · field_simp [hD_q, hJ_q]

end QuantumAlgorithmResearch.LCHSCommutatorScaling

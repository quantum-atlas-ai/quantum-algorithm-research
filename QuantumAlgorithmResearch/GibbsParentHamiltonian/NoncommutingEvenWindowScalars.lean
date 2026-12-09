import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredWindowScalars

/-!
# Rational window for a genuinely quadratic noncommuting source error

This file proves scalar arithmetic for the actual sharp local rate and the
centered Gaussian coercivity loss. It is not by itself a parent comparison.
The rate-dependent expression is intended for the symmetric physical time
remainder, with the proposal Gaussian variance beta^2/4. The entire budget
is rationally bounded at |beta|*k*K <= 1/5; no floating certificate is used.
-/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def noncommutingEvenGaussianRatio (β κ : ℝ) : ℝ :=
  2 * Real.exp (β ^ 2 * κ ^ 2 / 8) / (1 - etaCentered β κ)

noncomputable def noncommutingEvenSourceError (β κ : ℝ) : ℝ :=
  4 * (|β| * κ) ^ 2 / Real.pi ^ 2 *
    (noncommutingEvenGaussianRatio β κ ^ 2 / (Real.pi - |β| * κ) +
      Real.sqrt 2 * noncommutingEvenGaussianRatio β κ / (2 * Real.pi - |β| * κ))

theorem noncommutingEvenGaussianRatio_pos (β κ : ℝ)
    (heta : etaCentered β κ < 1) : 0 < noncommutingEvenGaussianRatio β κ := by
  unfold noncommutingEvenGaussianRatio
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sub_pos.mpr heta)

theorem noncommutingEvenSourceError_nonneg (β κ : ℝ)
    (heta : etaCentered β κ < 1) (hstrip : |β| * κ < Real.pi) :
    0 ≤ noncommutingEvenSourceError β κ := by
  have hb := (noncommutingEvenGaussianRatio_pos β κ heta).le
  have hd : 0 < Real.pi - |β| * κ := sub_pos.mpr hstrip
  have hd2 : 0 < 2 * Real.pi - |β| * κ := by linarith [Real.pi_pos]
  unfold noncommutingEvenSourceError
  positivity

@[simp] theorem noncommutingEvenSourceError_zero_rate (β : ℝ) :
    noncommutingEvenSourceError β 0 = 0 := by
  simp [noncommutingEvenSourceError]

@[simp] theorem noncommutingEvenSourceError_zero_beta (κ : ℝ) :
    noncommutingEvenSourceError 0 κ = 0 := by
  simp [noncommutingEvenSourceError]

private theorem sqrt_two_le_ninety_nine_seventieth :
    Real.sqrt 2 ≤ (99 / 70 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]

theorem noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (22 / 35 : ℝ) := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have hx : 0 ≤ |β| * (k : ℝ) * K := by positivity
  have hden : 0 < 1 - |β| * (k : ℝ) * K / 2 := by linarith
  have hs : 2 * Real.sqrt 2 ≤ (99 / 35 : ℝ) := by
    linarith [sqrt_two_le_ninety_nine_seventieth]
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2 * Real.sqrt 2 * (|β| * (k : ℝ) * K)) /
        (1 - |β| * (k : ℝ) * K / 2) := by rw [div_eq_mul_inv]; ring
    _ ≤ ((99 / 35 : ℝ) * (|β| * (k : ℝ) * K)) /
        (1 - |β| * (k : ℝ) * K / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hx) hden.le
    _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith)

private theorem evenGaussian_exp_le (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    Real.exp (β ^ 2 * κ ^ 2 / 8) ≤ (2450 / 2329 : ℝ) := by
  have hsq : β ^ 2 * κ ^ 2 ≤ (22 / 35 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg β) hκ) ha 2
    simpa only [mul_pow, sq_abs] using h
  have hq : β ^ 2 * κ ^ 2 / 8 ≤ (121 / 2450 : ℝ) := by nlinarith
  apply (Real.exp_le_exp.mpr hq).trans
  have h := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 121/2450) (by norm_num : (121/2450:ℝ) < 1)
  norm_num at h ⊢
  exact h

theorem etaCentered_le_oneFifth_budget (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    etaCentered β κ ≤ (11979 / 81515 : ℝ) := by
  have he := evenGaussian_exp_le β κ hκ ha
  have hn : 0 ≤ Real.exp (β ^ 2 * κ ^ 2 / 8) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hs : 2 * Real.sqrt 2 ≤ (99 / 35 : ℝ) := by
    linarith [sqrt_two_le_ninety_nine_seventieth]
  unfold etaCentered
  calc
    _ ≤ (99/35:ℝ) * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) :=
      mul_le_mul_of_nonneg_right hs hn
    _ ≤ _ := by nlinarith

theorem noncommutingEvenGaussianRatio_le_oneFifth_budget (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    noncommutingEvenGaussianRatio β κ ≤ (42875 / 17384 : ℝ) := by
  have he := evenGaussian_exp_le β κ hκ ha
  have hη := etaCentered_le_oneFifth_budget β κ hκ ha
  have hd : 0 < 1 - etaCentered β κ := by linarith
  unfold noncommutingEvenGaussianRatio
  apply (div_le_iff₀ hd).mpr
  nlinarith

private theorem evenSourceError_rational_cap {a B : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ (22/35:ℝ))
    (hB0 : 0 ≤ B) (hB : B ≤ (42875/17384:ℝ)) :
    4*a^2/Real.pi^2 *
      (B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a)) ≤
      (160644261067136 / 324699315997125 : ℝ) := by
  have hp : (25/8:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hp2 : (25/8:ℝ)^2 ≤ Real.pi^2 := pow_le_pow_left₀ (by norm_num) hp 2
  have hd1 : (699/280:ℝ) ≤ Real.pi-a := by linarith
  have hd2 : (787/140:ℝ) ≤ 2*Real.pi-a := by linarith
  have hd1p : 0 < Real.pi-a := by linarith
  have hd2p : 0 < 2*Real.pi-a := by linarith
  have hp2p : 0 < Real.pi^2 := pow_pos Real.pi_pos _
  have hBsq := pow_le_pow_left₀ hB0 hB 2
  have hasq := pow_le_pow_left₀ ha0 ha 2
  have h1 : B^2/(Real.pi-a) ≤ (42875/17384:ℝ)^2 / (699/280:ℝ) := by
    calc
      _ ≤ (42875/17384:ℝ)^2/(Real.pi-a) :=
        div_le_div_of_nonneg_right hBsq hd1p.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd1
  have h2 : Real.sqrt 2*B/(2*Real.pi-a) ≤
      ((99/70:ℝ)*(42875/17384:ℝ))/(787/140:ℝ) := by
    have hm := mul_le_mul sqrt_two_le_ninety_nine_seventieth hB hB0 (by norm_num : (0:ℝ) ≤ 99/70)
    calc
      _ ≤ ((99/70:ℝ)*(42875/17384:ℝ))/(2*Real.pi-a) :=
        div_le_div_of_nonneg_right hm hd2p.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2
  have hpre : 4*a^2/Real.pi^2 ≤ 4*(22/35:ℝ)^2/(25/8:ℝ)^2 := by
    calc
      _ ≤ 4*(22/35:ℝ)^2/Real.pi^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hasq (by norm_num)) hp2p.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  have hsum0 : 0 ≤ B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a) := by positivity
  have h := mul_le_mul hpre (add_le_add h1 h2) hsum0 (by norm_num : (0:ℝ) ≤ 4*(22/35:ℝ)^2/(25/8:ℝ)^2)
  norm_num at h ⊢
  exact h

/-- The exact rational source-error budget is strictly below one half. -/
theorem noncommutingEvenSourceError_lt_half_of_rate (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    noncommutingEvenSourceError β κ < (1/2:ℝ) := by
  have hη := etaCentered_le_oneFifth_budget β κ hκ ha
  have hη1 : etaCentered β κ < 1 := by linarith
  have hb0 := (noncommutingEvenGaussianRatio_pos β κ hη1).le
  have hb := noncommutingEvenGaussianRatio_le_oneFifth_budget β κ hκ ha
  exact (evenSourceError_rational_cap (mul_nonneg (abs_nonneg _) hκ) ha hb0 hb).trans_lt
    (by norm_num)

/-- Uniform original-locality sufficient window, independent of the system size. -/
theorem noncommutingEvenSourceError_lt_half_oneFifth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/5:ℝ)) :
    noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < (1/2:ℝ) :=
  noncommutingEvenSourceError_lt_half_of_rate β _
    (noncommutingPauliSharpRate_nonneg β K k)
    (noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

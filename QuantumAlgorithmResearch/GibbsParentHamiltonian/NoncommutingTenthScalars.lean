import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenWindowScalars

/-!
# Full-source error budget on the one-tenth locality window

For the actual local sharp rate, the integrated noncommuting even-source
error is at most 3/40. Both denominator strips are proved positive, using
the same centered proposal Gaussian as the existing one-fifth theorem.
The final bound is a rational comparison, not a numerical approximation.
-/
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem sqrt_two_le_ninety_nine_seventieth :
    Real.sqrt 2 ≤ (99 / 70 : ℝ) := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]

theorem noncommutingPauliSharpRate_scaled_le_three_tenths
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (3/10 : ℝ) := by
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

private theorem tenthGaussian_exp_le (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (3/10 : ℝ)) :
    Real.exp (β ^ 2 * κ ^ 2 / 8) ≤ (800/791 : ℝ) := by
  have hsq : β ^ 2 * κ ^ 2 ≤ (3/10 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg β) hκ) ha 2
    simpa only [mul_pow, sq_abs] using h
  have hq : β ^ 2 * κ ^ 2 / 8 ≤ (9/800 : ℝ) := by nlinarith
  apply (Real.exp_le_exp.mpr hq).trans
  have h := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 9/800) (by norm_num : (9/800:ℝ) < 1)
  norm_num at h ⊢
  exact h

theorem etaCentered_le_oneTenth_budget (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (3/10 : ℝ)) :
    etaCentered β κ ≤ (27/791 : ℝ) := by
  have he := tenthGaussian_exp_le β κ hκ ha
  have hn : 0 ≤ Real.exp (β ^ 2 * κ ^ 2 / 8) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hs : 2 * Real.sqrt 2 ≤ (99 / 35 : ℝ) := by
    linarith [sqrt_two_le_ninety_nine_seventieth]
  unfold etaCentered
  calc
    _ ≤ (99/35:ℝ) * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) :=
      mul_le_mul_of_nonneg_right hs hn
    _ ≤ _ := by nlinarith

theorem noncommutingEvenGaussianRatio_le_oneTenth_budget (β κ : ℝ) (hκ : 0 ≤ κ)
    (ha : |β| * κ ≤ (3/10 : ℝ)) :
    noncommutingEvenGaussianRatio β κ ≤ (21/10 : ℝ) := by
  have he := tenthGaussian_exp_le β κ hκ ha
  have hη := etaCentered_le_oneTenth_budget β κ hκ ha
  have hd : 0 < 1 - etaCentered β κ := by linarith
  unfold noncommutingEvenGaussianRatio
  apply (div_le_iff₀ hd).mpr
  nlinarith

private theorem tenthSourceError_rational_cap {a B : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ (3/10:ℝ))
    (hB0 : 0 ≤ B) (hB : B ≤ (21/10:ℝ)) :
    4*a^2/Real.pi^2 *
      (B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a)) ≤
      (39157425/523273621 : ℝ) := by
  have hp : (157/50:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hp2 : (157/50:ℝ)^2 ≤ Real.pi^2 := pow_le_pow_left₀ (by norm_num) hp 2
  have hd1 : (71/25:ℝ) ≤ Real.pi-a := by linarith
  have hd2 : (299/50:ℝ) ≤ 2*Real.pi-a := by linarith
  have hd1p : 0 < Real.pi-a := by linarith
  have hd2p : 0 < 2*Real.pi-a := by linarith
  have hp2p : 0 < Real.pi^2 := pow_pos Real.pi_pos _
  have hBsq := pow_le_pow_left₀ hB0 hB 2
  have hasq := pow_le_pow_left₀ ha0 ha 2
  have h1 : B^2/(Real.pi-a) ≤ (21/10:ℝ)^2 / (71/25:ℝ) := by
    calc
      _ ≤ (21/10:ℝ)^2/(Real.pi-a) :=
        div_le_div_of_nonneg_right hBsq hd1p.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd1
  have h2 : Real.sqrt 2*B/(2*Real.pi-a) ≤
      ((99/70:ℝ)*(21/10:ℝ))/(299/50:ℝ) := by
    have hm := mul_le_mul sqrt_two_le_ninety_nine_seventieth hB hB0 (by norm_num : (0:ℝ) ≤ 99/70)
    calc
      _ ≤ ((99/70:ℝ)*(21/10:ℝ))/(2*Real.pi-a) :=
        div_le_div_of_nonneg_right hm hd2p.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2
  have hpre : 4*a^2/Real.pi^2 ≤ 4*(3/10:ℝ)^2/(157/50:ℝ)^2 := by
    calc
      _ ≤ 4*(3/10:ℝ)^2/Real.pi^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hasq (by norm_num)) hp2p.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  have hsum0 : 0 ≤ B^2/(Real.pi-a) + Real.sqrt 2*B/(2*Real.pi-a) := by positivity
  have h := mul_le_mul hpre (add_le_add h1 h2) hsum0 (by norm_num : (0:ℝ) ≤ 4*(3/10:ℝ)^2/(157/50:ℝ)^2)
  norm_num at h ⊢
  exact h

/-- A rate bound gives a strict rational margin below 3/40. -/
theorem noncommutingEvenSourceError_le_three_fortieths_of_rate
    (β κ : ℝ) (hκ : 0 ≤ κ) (ha : |β| * κ ≤ (3/10 : ℝ)) :
    noncommutingEvenSourceError β κ ≤ (3/40 : ℝ) := by
  have hη := etaCentered_le_oneTenth_budget β κ hκ ha
  have hη1 : etaCentered β κ < 1 := by linarith
  have hb0 := (noncommutingEvenGaussianRatio_pos β κ hη1).le
  have hb := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ ha
  exact (tenthSourceError_rational_cap (mul_nonneg (abs_nonneg _) hκ) ha hb0 hb).trans
    (by norm_num)

/-- A one-tenth locality budget suffices at every allowed system size. -/
theorem noncommutingEvenSourceError_le_three_fortieths_oneTenth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) ≤ (3/40 : ℝ) :=
  noncommutingEvenSourceError_le_three_fortieths_of_rate β _
    (noncommutingPauliSharpRate_nonneg β K k)
    (noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianCenteredRemainder
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechIncrementMoment
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational constants for the centered noncommuting one-eighth window

These are scalar consequences of the actual local propagation rate and
centered Gaussian error, not assumptions on a parent operator. The wider
one-quarter and nine-twentieths analytic windows remain separate.
-/
open MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (19 / 50 : ℝ) := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have hx : 0 ≤ |β| * (k : ℝ) * K := by positivity
  have hden : 0 < 1 - |β| * (k : ℝ) * K / 2 := by linarith
  have hs : 2 * Real.sqrt 2 ≤ (57 / 20 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2 * Real.sqrt 2 * (|β| * (k : ℝ) * K)) / (1 - |β| * (k : ℝ) * K / 2) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ ((57 / 20 : ℝ) * (|β| * (k : ℝ) * K)) / (1 - |β| * (k : ℝ) * K / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hx) hden.le
    _ ≤ _ := by
      apply (div_le_iff₀ hden).mpr
      nlinarith

theorem etaCentered_le_one_eighteenth (β κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : |β| * κ ≤ (19 / 50 : ℝ)) : etaCentered β κ ≤ (1 / 18 : ℝ) := by
  have ha0 : 0 ≤ |β| * κ := mul_nonneg (abs_nonneg _) hκ
  have hsq : β ^ 2 * κ ^ 2 ≤ (19 / 50 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ ha0 hsmall 2
    simpa only [mul_pow, sq_abs] using h
  have hq : β ^ 2 * κ ^ 2 / 8 ≤ (361 / 20000 : ℝ) := by nlinarith
  have he : Real.exp (β ^ 2 * κ ^ 2 / 8) ≤ (20000 / 19639 : ℝ) := by
    apply (Real.exp_le_exp.mpr hq).trans
    have hb := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 361 / 20000) (by norm_num : (361 / 20000 : ℝ) < 1)
    norm_num at hb ⊢
    exact hb
  have hs : 2 * Real.sqrt 2 ≤ (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hpos : 0 ≤ Real.exp (β ^ 2 * κ ^ 2 / 8) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  unfold etaCentered
  calc
    _ ≤ 3 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) := mul_le_mul_of_nonneg_right hs hpos
    _ ≤ _ := by nlinarith

theorem etaCentered_noncommuting_le_one_eighteenth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k) ≤ (1 / 18 : ℝ) :=
  etaCentered_le_one_eighteenth β _ (noncommutingPauliSharpRate_nonneg β K k)
    (noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth β K hK0 k hsmall)

theorem integral_sechTime_noncommuting_centered_window_le
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ≤
      (6 / 5 : ℝ) := by
  have ha := noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth β K hK0 k hsmall
  rw [abs_of_pos hβ] at ha
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hden : 0 < Real.pi * (Real.pi - β * noncommutingPauliSharpRate β K k) :=
    mul_pos Real.pi_pos (by linarith)
  have hlo : (393 / 50 : ℝ) ≤ Real.pi * (Real.pi - β * noncommutingPauliSharpRate β K k) := by
    have h := mul_le_mul (show (3 : ℝ) ≤ Real.pi by linarith)
      (show (131 / 50 : ℝ) ≤ Real.pi - β * noncommutingPauliSharpRate β K k by linarith)
      (by norm_num : (0 : ℝ) ≤ 131 / 50) Real.pi_pos.le
    norm_num at h ⊢
    exact h
  have hf : 4 * (β * noncommutingPauliSharpRate β K k) /
      (Real.pi * (Real.pi - β * noncommutingPauliSharpRate β K k)) ≤ (1 / 5 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have h := integral_sechTime_twoKappa_le_one_add hβ
    (noncommutingPauliSharpRate_nonneg β K k) (by linarith)
  linarith

theorem noncommutingCenteredComparison_scalar_bound :
    ((19 / 17 : ℝ) ^ 2) * (6 / 5 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num

/-- A wider, non-sharp domain still has strictly positive centered coercivity. -/
theorem noncommutingPauliSharpRate_scaled_le_sqrt_two
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ Real.sqrt 2 := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have hden : 0 < 1 - |β| * (k : ℝ) * K / 2 := by linarith
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2 * Real.sqrt 2 * (|β| * (k : ℝ) * K)) / (1 - |β| * (k : ℝ) * K / 2) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ hden).mpr
      have h := mul_nonneg (Real.sqrt_nonneg (2 : ℝ))
        (show 0 ≤ (2 : ℝ) - 5 * (|β| * (k : ℝ) * K) by linarith)
      nlinarith

theorem etaCentered_le_seven_eighths (β κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : |β| * κ ≤ Real.sqrt 2) : etaCentered β κ ≤ (7 / 8 : ℝ) := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : β ^ 2 * κ ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hκ) hsmall 2
    simpa only [mul_pow, sq_abs, hs] using h
  have he8 : Real.exp (1 / 8 : ℝ) ≤ (8 / 7 : ℝ) := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
    norm_num at h ⊢
    exact h
  have he4 : Real.exp (1 / 4 : ℝ) ≤ (64 / 49 : ℝ) := by
    have h := pow_le_pow_left₀ (Real.exp_nonneg (1 / 8 : ℝ)) he8 2
    have he : Real.exp (1 / 8 : ℝ) ^ 2 = Real.exp (1 / 4 : ℝ) := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [he] at h
    norm_num at h ⊢
    exact h
  have he := (Real.exp_le_exp.mpr (show β ^ 2 * κ ^ 2 / 8 ≤ (1 / 4 : ℝ) by nlinarith)).trans he4
  have hroot : 2 * Real.sqrt 2 ≤ (20 / 7 : ℝ) := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hp : 0 ≤ Real.exp (β ^ 2 * κ ^ 2 / 8) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  unfold etaCentered
  calc
    _ ≤ (20 / 7 : ℝ) * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1) := mul_le_mul_of_nonneg_right hroot hp
    _ ≤ _ := by nlinarith

theorem etaCentered_noncommuting_le_seven_eighths
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k) ≤ (7 / 8 : ℝ) :=
  etaCentered_le_seven_eighths β _ (noncommutingPauliSharpRate_nonneg β K k)
    (noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k hsmall)

/-- The complete model coefficient assembled from centered coercivity
and the baseline-preserving source moment. -/
noncomputable def noncommutingCenteredParentConstant (β K : ℝ) (k : ℕ) : ℝ :=
  ((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
    (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
      (1 + 4 * (|β| * noncommutingPauliSharpRate β K k) /
        (Real.pi * (Real.pi - |β| * noncommutingPauliSharpRate β K k)))

private theorem centeredMoment_le_six_fifths {a : ℝ} (ha : a ≤ (19 / 50 : ℝ)) :
    1 + 4 * a / (Real.pi * (Real.pi - a)) ≤ (6 / 5 : ℝ) := by
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hd : 0 < Real.pi * (Real.pi-a) := mul_pos Real.pi_pos (by linarith)
  have hlo : (393 / 50 : ℝ) ≤ Real.pi * (Real.pi-a) := by
    have h := mul_le_mul (show (3 : ℝ) ≤ Real.pi by linarith)
      (show (131 / 50 : ℝ) ≤ Real.pi-a by linarith) (by norm_num : (0 : ℝ) ≤ 131/50) Real.pi_pos.le
    norm_num at h ⊢
    exact h
  have hfrac : 4*a/(Real.pi*(Real.pi-a)) ≤ (1/5 : ℝ) := (div_le_iff₀ hd).mpr (by nlinarith)
  linarith

private theorem centeredMoment_le_seven_thirds {a : ℝ} (ha : a ≤ (3 / 2 : ℝ)) :
    1 + 4 * a / (Real.pi * (Real.pi - a)) ≤ (7 / 3 : ℝ) := by
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hd : 0 < Real.pi * (Real.pi-a) := mul_pos Real.pi_pos (by linarith)
  have hlo : (9 / 2 : ℝ) ≤ Real.pi * (Real.pi-a) := by
    have h := mul_le_mul (show (3 : ℝ) ≤ Real.pi by linarith)
      (show (3 / 2 : ℝ) ≤ Real.pi-a by linarith) (by norm_num : (0 : ℝ) ≤ 3/2) Real.pi_pos.le
    norm_num at h ⊢
    exact h
  have hfrac : 4*a/(Real.pi*(Real.pi-a)) ≤ (4/3 : ℝ) := (div_le_iff₀ hd).mpr (by nlinarith)
  linarith

theorem noncommutingCenteredParentConstant_le_three_halves
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    noncommutingCenteredParentConstant β K k ≤ (3 / 2 : ℝ) := by
  let η := etaCentered β (noncommutingPauliSharpRate β K k)
  have hη0 : 0 ≤ η := etaCentered_nonneg _ _
  have hη : η ≤ (1 / 18 : ℝ) := etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall
  have hd : 0 < 1-η := by linarith
  have hr : (1+η)/(1-η) ≤ (19/17 : ℝ) := (div_le_iff₀ hd).mpr (by nlinarith)
  have hr0 : 0 ≤ (1+η)/(1-η) := div_nonneg (by linarith) hd.le
  have hm := centeredMoment_le_six_fifths
    (noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth β K hK0 k hsmall)
  have ha0 : 0 ≤ |β| * noncommutingPauliSharpRate β K k :=
    mul_nonneg (abs_nonneg _) (noncommutingPauliSharpRate_nonneg β K k)
  have hstrip : |β| * noncommutingPauliSharpRate β K k < Real.pi := by
    have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have ha := noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k
      (show |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ) by linarith)
    have hr : Real.sqrt (2 : ℝ) < (3 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
    linarith
  have hm0 : 0 ≤ 1 + 4 * (|β| * noncommutingPauliSharpRate β K k) /
      (Real.pi * (Real.pi - |β| * noncommutingPauliSharpRate β K k)) := by
    apply add_nonneg zero_le_one
    exact div_nonneg (mul_nonneg (by norm_num) ha0)
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hstrip.le))
  unfold noncommutingCenteredParentConstant
  calc
    _ ≤ ((19/17 : ℝ)^2)*(6/5 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ hr0 hr 2) hm
        hm0 (by norm_num)
    _ ≤ _ := noncommutingCenteredComparison_scalar_bound

theorem noncommutingCenteredParentConstant_le_525
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    noncommutingCenteredParentConstant β K k ≤ (525 : ℝ) := by
  let η := etaCentered β (noncommutingPauliSharpRate β K k)
  have hη0 : 0 ≤ η := etaCentered_nonneg _ _
  have hη : η ≤ (7 / 8 : ℝ) := etaCentered_noncommuting_le_seven_eighths β K hK0 k hsmall
  have hd : 0 < 1-η := by linarith
  have hr : (1+η)/(1-η) ≤ (15 : ℝ) := (div_le_iff₀ hd).mpr (by nlinarith)
  have hr0 : 0 ≤ (1+η)/(1-η) := div_nonneg (by linarith) hd.le
  have hs : Real.sqrt (2 : ℝ) ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2 : ℝ)]
  have ha := (noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k hsmall).trans hs
  have hm := centeredMoment_le_seven_thirds ha
  have ha0 : 0 ≤ |β| * noncommutingPauliSharpRate β K k :=
    mul_nonneg (abs_nonneg _) (noncommutingPauliSharpRate_nonneg β K k)
  have hstrip : |β| * noncommutingPauliSharpRate β K k < Real.pi := by
    have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have ha := noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k
      (show |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ) by linarith)
    have hr : Real.sqrt (2 : ℝ) < (3 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
    linarith
  have hm0 : 0 ≤ 1 + 4 * (|β| * noncommutingPauliSharpRate β K k) /
      (Real.pi * (Real.pi - |β| * noncommutingPauliSharpRate β K k)) := by
    apply add_nonneg zero_le_one
    exact div_nonneg (mul_nonneg (by norm_num) ha0)
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hstrip.le))
  unfold noncommutingCenteredParentConstant
  calc
    _ ≤ (15 : ℝ)^2*(7/3 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ hr0 hr 2) hm hm0 (by norm_num)
    _ = _ := by norm_num

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.DenseHistory.SpectralIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Bounds for the exact integral filter and its frequency perturbations.
Both input frequencies must have a certified gap for the perturbation bound;
no numerical equality test is used to decide a zero-frequency mode. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

/-- Unit-modulus phases give a duration bound, including the exact zero mode. -/
theorem phase_integral_norm_le_duration (ω T : ℝ) : ‖phaseIntegral ω T‖ ≤ |T| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (C := 1)
    (f := fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    (fun t _ => by rw [Complex.norm_exp]; simp)
  simpa only [phase_integral_eq, sub_zero, one_mul] using h

/-- The exact filter obeys both its duration and its certified-gap bounds. -/
theorem phase_integral_norm_le_gap (ω T Δ : ℝ) (hΔ : 0 < Δ) (hgap : Δ ≤ |ω|) :
    ‖phaseIntegral ω T‖ ≤ min |T| (2 / Δ) := by
  have hω : ω ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hgap
    exact (not_le_of_gt hΔ) hgap
  apply le_min (phase_integral_norm_le_duration ω T)
  exact (phase_integral_norm_le ω T hω).trans
    (div_le_div_of_nonneg_left zero_le_two hΔ hgap)

private theorem phase_difference_norm_le (ω ν T : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
      Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))‖ ≤ |T| * |ω - ν| := by
  have heq : Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
      Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ)) =
      Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ)) *
        (Complex.exp (Complex.I * ((ω - ν : ℝ) : ℂ) * (T : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hunit : ‖Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hsmall : ‖Complex.exp (Complex.I * ((ω - ν : ℝ) : ℂ) * (T : ℂ)) - 1‖ ≤
      |(ω - ν) * T| := by
    simpa only [Complex.ofReal_mul, mul_assoc, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (ω - ν) * T))
  rw [heq, norm_mul, hunit, one_mul]
  exact hsmall.trans_eq (by rw [abs_mul, mul_comm])

/-- Frequency uncertainty is charged explicitly through its duration-sensitive
coefficient error. Both the true and approximate frequencies retain their gap. -/
theorem phase_integral_frequency_error (ω ν T Δ : ℝ) (hΔ : 0 < Δ)
    (hω : Δ ≤ |ω|) (hν : Δ ≤ |ν|) :
    ‖phaseIntegral ω T - phaseIntegral ν T‖ ≤
      (|T| / Δ + 2 / Δ ^ 2) * |ω - ν| := by
  have hωne : ω ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hω
    exact (not_le_of_gt hΔ) hω
  have hνne : ν ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hν
    exact (not_le_of_gt hΔ) hν
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνne
  have hdecomp : phaseIntegral ω T - phaseIntegral ν T =
      (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
        Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))) /
          (Complex.I * (ω : ℂ)) +
      (phaseIntegral ν T * ((ν - ω : ℝ) : ℂ)) / (ω : ℂ) := by
    simp only [phaseIntegral, if_neg hωne, if_neg hνne]
    push_cast
    field_simp [hωc, hνc]
    ring
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hnum : ‖((ν - ω : ℝ) : ℂ)‖ = |ω - ν| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hFν : ‖phaseIntegral ν T‖ ≤ 2 / Δ :=
    (phase_integral_norm_le_gap ν T Δ hΔ hν).trans (min_le_right _ _)
  have hfirst :
      ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
        Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))‖ / |ω| ≤
          (|T| * |ω - ν|) / Δ := by
    exact (div_le_div_of_nonneg_right (phase_difference_norm_le ω ν T) (abs_nonneg ω)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg T) (abs_nonneg (ω - ν))) hΔ hω)
  have hsecond : (‖phaseIntegral ν T‖ * |ω - ν|) / |ω| ≤
      ((2 / Δ) * |ω - ν|) / Δ := by
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFν (abs_nonneg (ω - ν))) (abs_nonneg ω)).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg zero_le_two hΔ.le) (abs_nonneg (ω - ν))) hΔ hω)
  rw [hdecomp]
  calc
    ‖(Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
          Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))) / (Complex.I * (ω : ℂ)) +
        (phaseIntegral ν T * ((ν - ω : ℝ) : ℂ)) / (ω : ℂ)‖ ≤
        ‖(Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
          Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))) / (Complex.I * (ω : ℂ))‖ +
        ‖(phaseIntegral ν T * ((ν - ω : ℝ) : ℂ)) / (ω : ℂ)‖ := norm_add_le _ _
    _ = ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) -
          Complex.exp (Complex.I * (ν : ℂ) * (T : ℂ))‖ / |ω| +
        (‖phaseIntegral ν T‖ * |ω - ν|) / |ω| := by
      rw [norm_div, hden, norm_div, norm_mul, hnum, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|T| * |ω - ν|) / Δ + ((2 / Δ) * |ω - ν|) / Δ :=
      add_le_add hfirst hsecond
    _ = (|T| / Δ + 2 / Δ ^ 2) * |ω - ν| := by
      simp only [div_eq_mul_inv, pow_two]
      ring

/-- Opposite real frequencies give conjugate filters, including the zero mode.
This supplies the Hermitian off-diagonal pairing used by the actual Pauli readout. -/
theorem phase_integral_neg (ω T : ℝ) : phaseIntegral (-ω) T = star (phaseIntegral ω T) := by
  by_cases hω : ω = 0
  · simp [phaseIntegral, hω]
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr hω
    have he : Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (T : ℂ)) =
        star (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))) := by
      change _ = starRingEnd ℂ _
      rw [← Complex.exp_conj]
      congr 1
      simp
    have hd : Complex.I * ((-ω : ℝ) : ℂ) = star (Complex.I * (ω : ℂ)) := by
      simp
    simp only [phaseIntegral, if_neg hneg, if_neg hω, star_div₀, star_sub, star_one]
    rw [he, hd]

end QuantumAlgorithmResearch.DenseHistory

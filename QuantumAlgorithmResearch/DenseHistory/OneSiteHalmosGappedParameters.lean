import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Ring
/-!
Actual ceiling-selected real hard-pair parameters in the fixed-gap regime.
The only hypotheses are the original five domain/accuracy inequalities.
The integer ceiling is a mathematical choice of supplied-oracle instances;
this file is not a finite numerical reader or a known-oracle compiler.

The final sine quotient is a scalar separation lemma. It is not defined to
be a physical integral and uses no caller integral-value law. Its future
physical integral consumer, the canonical gap and two-point oracle distance
are deliberately separate. No query lower bound is asserted here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedParameters

noncomputable def counter (Δ T : ℝ) : ℤ := Int.ceil (Δ*T/(2*Real.pi))

noncomputable def omega0 (Δ T : ℝ) : ℝ := 2*Real.pi*(counter Δ T : ℝ)/T

noncomputable def deltaOmega (Δ T eps : ℝ) : ℝ := 32*eps*omega0 Δ T/T

noncomputable def omega1 (Δ T eps : ℝ) : ℝ := omega0 Δ T+deltaOmega Δ T eps

/-- Only the original input promises; none is an output-parameter certificate. -/
structure Regime (a Δ T eps : ℝ) : Prop where
  gap_pos : 0 < Δ
  accuracy_pos : 0 < eps
  scale_lower : 4*Δ ≤ a
  long_time : 8 ≤ Δ*T
  accuracy_upper : eps ≤ 1/(64*Δ)

variable {a Δ T eps : ℝ}

theorem time_pos (h : Regime a Δ T eps) : 0 < T := by
  have hp : 0 < Δ*T := lt_of_lt_of_le (by norm_num) h.long_time
  exact pos_of_mul_pos_right hp h.gap_pos.le

theorem scale_pos (h : Regime a Δ T eps) : 0 < a := by
  linarith [h.gap_pos, h.scale_lower]

theorem omega0_bounds (h : Regime a Δ T eps) :
    Δ ≤ omega0 Δ T ∧ omega0 Δ T < 2*Δ := by
  have hp : 0 < 2*Real.pi := by positivity
  have ht := time_pos h
  have hklo := Int.le_ceil (Δ*T/(2*Real.pi))
  have hkhi := Int.ceil_lt_add_one (Δ*T/(2*Real.pi))
  change Δ*T/(2*Real.pi) ≤ (counter Δ T : ℝ) at hklo
  change (counter Δ T : ℝ) < Δ*T/(2*Real.pi)+1 at hkhi
  have hlo := (div_le_iff₀ hp).mp hklo
  have hhi := mul_lt_mul_of_pos_right hkhi hp
  have hcancel : Δ*T/(2*Real.pi)*(2*Real.pi) = Δ*T :=
    div_mul_cancel₀ _ (ne_of_gt hp)
  rw [add_mul, hcancel, one_mul] at hhi
  have hpi : 2*Real.pi < Δ*T :=
    lt_of_lt_of_le (by nlinarith [Real.pi_lt_four]) h.long_time
  constructor
  · apply (le_div_iff₀ ht).mpr
    nlinarith
  · apply (div_lt_iff₀ ht).mpr
    nlinarith

theorem omega0_pos (h : Regime a Δ T eps) : 0 < omega0 Δ T :=
  lt_of_lt_of_le h.gap_pos (omega0_bounds h).1

theorem deltaOmega_pos (h : Regime a Δ T eps) : 0 < deltaOmega Δ T eps := by
  unfold deltaOmega
  exact div_pos (mul_pos (mul_pos (by norm_num) h.accuracy_pos) (omega0_pos h)) (time_pos h)

private theorem scaled_accuracy_le_one (h : Regime a Δ T eps) : eps*(64*Δ) ≤ 1 :=
  (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) h.gap_pos)).mp h.accuracy_upper

theorem deltaOmega_le_sixteenth (h : Regime a Δ T eps) :
    deltaOmega Δ T eps ≤ omega0 Δ T/16 := by
  have he := scaled_accuracy_le_one h
  have hcoeff : 512*eps ≤ T := by
    apply (mul_le_mul_iff_of_pos_left h.gap_pos).mp
    nlinarith [h.long_time]
  have hsmall : 32*eps ≤ T/16 := by linarith
  unfold deltaOmega
  apply (div_le_iff₀ (time_pos h)).mpr
  calc
    32*eps*omega0 Δ T ≤ (T/16)*omega0 Δ T :=
      mul_le_mul_of_nonneg_right hsmall (omega0_pos h).le
    _ = (omega0 Δ T/16)*T := by ring

theorem deltaOmega_mul_time (h : Regime a Δ T eps) :
    deltaOmega Δ T eps*T = 32*eps*omega0 Δ T := by
  unfold deltaOmega
  exact div_mul_cancel₀ _ (ne_of_gt (time_pos h))

theorem phase_bounds (h : Regime a Δ T eps) :
    0 < deltaOmega Δ T eps*T ∧ deltaOmega Δ T eps*T ≤ 1 := by
  refine ⟨mul_pos (deltaOmega_pos h) (time_pos h), ?_⟩
  rw [deltaOmega_mul_time h]
  calc
    32*eps*omega0 Δ T ≤ 32*eps*(2*Δ) :=
      mul_le_mul_of_nonneg_left (omega0_bounds h).2.le
        (mul_nonneg (by norm_num) h.accuracy_pos.le)
    _ = eps*(64*Δ) := by ring
    _ ≤ 1 := scaled_accuracy_le_one h

theorem omega1_pos (h : Regime a Δ T eps) : 0 < omega1 Δ T eps :=
  add_pos (omega0_pos h) (deltaOmega_pos h)

theorem omega1_le_twice (h : Regime a Δ T eps) : omega1 Δ T eps ≤ 2*omega0 Δ T := by
  have hd := deltaOmega_le_sixteenth h
  have hp := omega0_pos h
  unfold omega1
  linarith

theorem omega1_le_scale (h : Regime a Δ T eps) : omega1 Δ T eps ≤ a := by
  have hd := deltaOmega_le_sixteenth h
  have hw := (omega0_bounds h).2
  unfold omega1
  linarith [h.scale_lower, h.gap_pos]

theorem omega0_mul_time (h : Regime a Δ T eps) :
    omega0 Δ T*T = 2*Real.pi*(counter Δ T : ℝ) := by
  unfold omega0
  exact div_mul_cancel₀ _ (ne_of_gt (time_pos h))

theorem sin_omega0_time (h : Regime a Δ T eps) : Real.sin (omega0 Δ T*T) = 0 := by
  rw [omega0_mul_time h, show 2*Real.pi*(counter Δ T : ℝ) =
    (counter Δ T : ℝ)*(2*Real.pi) by ring]
  simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 (counter Δ T)

theorem sin_omega1_time (h : Regime a Δ T eps) :
    Real.sin (omega1 Δ T eps*T) = Real.sin (deltaOmega Δ T eps*T) := by
  have he : omega1 Δ T eps*T =
      deltaOmega Δ T eps*T+(counter Δ T : ℝ)*(2*Real.pi) := by
    unfold omega1
    rw [add_mul, omega0_mul_time h]
    ring
  rw [he, Real.sin_add_int_mul_two_pi]

private theorem half_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x/2 ≤ Real.sin x := by
  have hxpi : x ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
  have hcoeff : (1/2 : ℝ) ≤ 2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  calc
    x/2 = (1/2)*x := by ring
    _ ≤ (2/Real.pi)*x := mul_le_mul_of_nonneg_right hcoeff hx0
    _ ≤ Real.sin x := Real.mul_le_sin hx0 hxpi

/-- Scalar separation only; the physical integral identification is separate. -/
theorem sine_quotient_lower (h : Regime a Δ T eps) :
    4*eps ≤ Real.sin (deltaOmega Δ T eps*T)/(2*omega1 Δ T eps) := by
  have hb := phase_bounds h
  have hs := half_le_sin hb.1.le hb.2
  rw [deltaOmega_mul_time h] at hs
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (omega1_pos h))).mpr
  calc
    4*eps*(2*omega1 Δ T eps) ≤ 4*eps*(4*omega0 Δ T) :=
      mul_le_mul_of_nonneg_left (by linarith [omega1_le_twice h])
        (mul_nonneg (by norm_num) h.accuracy_pos.le)
    _ = (32*eps*omega0 Δ T)/2 := by ring
    _ ≤ Real.sin (deltaOmega Δ T eps*T) := by
      simpa only [deltaOmega_mul_time h] using hs

/-- No generated-bound certificates are inputs: just the original five promises. -/
theorem parameters (a Δ T eps : ℝ) (hΔ : 0 < Δ) (heps : 0 < eps)
    (ha : 4*Δ ≤ a) (hT : 8 ≤ Δ*T) (hacc : eps ≤ 1/(64*Δ)) :
    0 < T ∧ 0 < a ∧
      (Δ ≤ omega0 Δ T ∧ omega0 Δ T < 2*Δ) ∧
      (0 < deltaOmega Δ T eps ∧ deltaOmega Δ T eps ≤ omega0 Δ T/16) ∧
      (0 < deltaOmega Δ T eps*T ∧ deltaOmega Δ T eps*T ≤ 1) ∧
      omega1 Δ T eps ≤ a ∧
      omega0 Δ T*T = 2*Real.pi*(counter Δ T : ℝ) ∧
      Real.sin (omega0 Δ T*T) = 0 ∧
      Real.sin (omega1 Δ T eps*T) = Real.sin (deltaOmega Δ T eps*T) ∧
      4*eps ≤ Real.sin (deltaOmega Δ T eps*T)/(2*omega1 Δ T eps) := by
  let h : Regime a Δ T eps := ⟨hΔ, heps, ha, hT, hacc⟩
  exact ⟨time_pos h, scale_pos h, omega0_bounds h,
    ⟨deltaOmega_pos h, deltaOmega_le_sixteenth h⟩, phase_bounds h,
    omega1_le_scale h, omega0_mul_time h, sin_omega0_time h, sin_omega1_time h,
    sine_quotient_lower h⟩

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGappedParameters

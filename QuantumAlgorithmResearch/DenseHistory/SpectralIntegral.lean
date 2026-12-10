import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
/-! Exact finite-frequency integration with the zero-frequency contribution
retained. The certified gap bounds only the oscillatory contribution. These
identities do not provide spectral access or a quantum estimator. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

/-- The integral of one real-frequency phase, including its continuous zero mode. -/
noncomputable def phaseIntegral (ω T : ℝ) : ℂ :=
  if ω = 0 then (T : ℂ) else
    (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1) /
      (Complex.I * (ω : ℂ))

/-- An actual finite superposition of complex phase signals. -/
noncomputable def modeSignal {C : Type*} [Fintype C]
    (c : C → ℂ) (ω : C → ℝ) (t : ℝ) : ℂ :=
  ∑ j, c j * Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ))

/-- Exact interval integration for every real duration and frequency. -/
theorem phase_integral_eq (ω T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) = phaseIntegral ω T := by
  by_cases hω : ω = 0
  · simp [phaseIntegral, hω]
  · have hc : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    simpa [phaseIntegral, hω] using
      (integral_exp_mul_complex (a := 0) (b := T) hc)

/-- Cancellation bounds a nonzero-frequency contribution independently of duration. -/
theorem phase_integral_norm_le (ω T : ℝ) (hω : ω ≠ 0) :
    ‖phaseIntegral ω T‖ ≤ 2 / |ω| := by
  have hn : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
    calc
      ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ ≤
          ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp]; simp; norm_num
  rw [phaseIntegral, if_neg hω, norm_div, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right hn (abs_nonneg ω)

/-- Integration commutes with the finite signal, with no zero modes discarded. -/
theorem mode_signal_integral {C : Type*} [Fintype C]
    (c : C → ℂ) (ω : C → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, modeSignal c ω t) = ∑ j, c j * phaseIntegral (ω j) T := by
  have hcont (j : C) : Continuous (fun t : ℝ =>
      c j * Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ))) := by
    fun_prop
  unfold modeSignal
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (hcont j).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, phase_integral_eq]

/-- The zero-frequency mass contributes its full linear-duration term. -/
theorem mode_integral_zero_split {C : Type*} [Fintype C]
    (c : C → ℂ) (ω : C → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, modeSignal c ω t) =
      (T : ℂ) * (∑ j, if ω j = 0 then c j else 0) +
      ∑ j, if ω j = 0 then 0 else c j * phaseIntegral (ω j) T := by
  rw [mode_signal_integral, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ω j = 0
  · simp [phaseIntegral, hj, mul_comm]
  · simp [hj]

/-- A certified nonzero-frequency gap controls only the oscillatory remainder.
The coefficient mass is explicit, and may itself depend on dimension. -/
theorem mode_integral_oscillatory_bound {C : Type*} [Fintype C]
    (c : C → ℂ) (ω : C → ℝ) (T Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ j, ω j ≠ 0 → Δ ≤ |ω j|) :
    ‖(∫ t in (0 : ℝ)..T, modeSignal c ω t) -
        (T : ℂ) * (∑ j, if ω j = 0 then c j else 0)‖ ≤
      (2 / Δ) * ∑ j, if ω j = 0 then 0 else ‖c j‖ := by
  rw [mode_integral_zero_split, add_sub_cancel_left]
  calc
    ‖∑ j, if ω j = 0 then 0 else c j * phaseIntegral (ω j) T‖ ≤
        ∑ j, ‖if ω j = 0 then 0 else c j * phaseIntegral (ω j) T‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, (2 / Δ) * (if ω j = 0 then 0 else ‖c j‖) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : ω j = 0
      · simp [hj]
      · rw [if_neg hj, if_neg hj, norm_mul]
        have hk : ‖phaseIntegral (ω j) T‖ ≤ 2 / Δ :=
          (phase_integral_norm_le (ω j) T hj).trans
            (div_le_div_of_nonneg_left zero_le_two hΔ (hgap j hj))
        calc
          ‖c j‖ * ‖phaseIntegral (ω j) T‖ ≤ ‖c j‖ * (2 / Δ) :=
            mul_le_mul_of_nonneg_left hk (norm_nonneg _)
          _ = (2 / Δ) * ‖c j‖ := mul_comm _ _
    _ = (2 / Δ) * ∑ j, if ω j = 0 then 0 else ‖c j‖ :=
      (Finset.mul_sum _ _ _).symm

end QuantumAlgorithmResearch.DenseHistory

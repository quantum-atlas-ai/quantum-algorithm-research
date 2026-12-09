import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Coherent-offset promise clusters

The offset is inside one complex amplitude, not a mixture of probabilities.
The strict report separation is proved only on the displayed good clusters.
No assumption that all prior samples satisfy the promise is made.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- Coherent offset applied to a complex phase average. -/
noncomputable def poissonOffsetValue (m : ℝ) (t : ℂ) : ℝ :=
  ‖(m : ℂ) + (1-m : ℂ) * t‖

/-- Reverse triangle inequality with an explicitly nonnegative real centre. -/
theorem poisson_offset_value_error (m s : ℝ) (hm : m ≤ 1)
    (hc : 0 ≤ m + (1-m)*s) (t : ℂ) :
    |poissonOffsetValue m t - (m+(1-m)*s)| ≤ (1-m)*‖t-(s:ℂ)‖ := by
  have he : ((m:ℂ)+(1-m:ℂ)*t)-((m+(1-m)*s:ℝ):ℂ) =
      (1-m:ℂ)*(t-(s:ℂ)) := by push_cast; ring
  have hn : ‖((m+(1-m)*s:ℝ):ℂ)‖ = m+(1-m)*s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc]
  have h := abs_norm_sub_norm_le ((m:ℂ)+(1-m:ℂ)*t) ((m+(1-m)*s:ℝ):ℂ)
  rw [hn, he, norm_mul] at h
  have hc2 : ‖(1-m:ℂ)‖ = 1-m := by
    rw [show (1-m:ℂ) = ((1-m:ℝ):ℂ) by simp]
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hm)]
  rw [hc2] at h
  exact h

/-- Two concentrated phase clusters lie inside the original fixed interval,
and every accurate report is strictly separated by the common midpoint. -/
theorem poisson_offset_promise_clusters (alpha beta epsilon rho : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 ≤ rho)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha)) :
    let m := (alpha+beta)/2
    (∀ t : ℂ, ‖t-(-rho:ℂ)‖ ≤ rho/4 →
      alpha ≤ poissonOffsetValue m t ∧ poissonOffsetValue m t ≤ beta ∧
      ∀ report : ℝ, |report-poissonOffsetValue m t| ≤ epsilon → report < m) ∧
    (∀ t : ℂ, ‖t-(rho:ℂ)‖ ≤ rho/4 →
      alpha ≤ poissonOffsetValue m t ∧ poissonOffsetValue m t ≤ beta ∧
      ∀ report : ℝ, |report-poissonOffsetValue m t| ≤ epsilon → m < report) := by
  dsimp only
  let m := (alpha+beta)/2
  have hm : m < 1 := by dsimp [m]; linarith
  have hk : 0 ≤ 1-m := by linarith
  have hminus : 0 ≤ m+(1-m)*(-rho) := by dsimp [m]; nlinarith
  have hplus : 0 ≤ m+(1-m)*rho := by dsimp [m]; nlinarith
  constructor
  · intro t ht
    have ht' : ‖t-((-rho:ℝ):ℂ)‖ ≤ rho/4 := by simpa using ht
    have h := (poisson_offset_value_error m (-rho) hm.le hminus t).trans
      (mul_le_mul_of_nonneg_left ht' hk)
    rcases abs_le.mp h with ⟨hl,hu⟩
    refine ⟨?_,?_,?_⟩
    · dsimp [m] at *; nlinarith
    · dsimp [m] at *; nlinarith
    · intro report hreport
      rcases abs_le.mp hreport with ⟨_,hur⟩
      dsimp [m] at *; nlinarith
  · intro t ht
    have h := (poisson_offset_value_error m rho hm.le hplus t).trans
      (mul_le_mul_of_nonneg_left ht hk)
    rcases abs_le.mp h with ⟨hl,hu⟩
    refine ⟨?_,?_,?_⟩
    · dsimp [m] at *; nlinarith
    · dsimp [m] at *; nlinarith
    · intro report hreport
      rcases abs_le.mp hreport with ⟨hlr,_⟩
      dsimp [m] at *; nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

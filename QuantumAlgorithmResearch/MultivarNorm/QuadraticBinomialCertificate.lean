module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialData
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticCertificate
/-! # Generate an exact ideal certificate directly from the two target coefficients -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The proposed scale is nonnegative, and zero only for the zero polynomial. -/
theorem quadratic_binomial_scale_nonneg (d z : ℂ) : 0 ≤ quadraticBinomialScale d z := by
  unfold quadraticBinomialScale
  positivity

/-- The positive-scale precondition excludes precisely the zero polynomial. -/
theorem quadratic_binomial_scale_pos_iff (d z : ℂ) :
    0 < quadraticBinomialScale d z ↔ d ≠ 0 ∨ z ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨rfl,rfl⟩ := hn
    simp [quadraticBinomialScale] at h
  · rintro (hd | hz)
    · have hp := norm_pos_iff.mpr hd
      unfold quadraticBinomialScale
      positivity
    · have hp := norm_pos_iff.mpr hz
      unfold quadraticBinomialScale
      positivity

theorem quadratic_binomial_phase_bound (z : ℂ) : ‖quadraticBinomialPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [quadraticBinomialPhase, hz]
  · simp [quadraticBinomialPhase, norm_ne_zero_iff.mpr hz]

theorem quadratic_binomial_amplitude_sq (d z : ℂ) (hB : 0 < quadraticBinomialScale d z) :
    quadraticBinomialAmplitude d z ^ 2 = ‖z‖ / (2 * quadraticBinomialScale d z) := by
  unfold quadraticBinomialAmplitude
  exact Real.sq_sqrt (div_nonneg (norm_nonneg z) (by positivity))

/-- The two-coordinate contraction guard is saturated, rather than enlarged by a fixed loss. -/
theorem quadratic_binomial_guard (d z : ℂ) (hB : 0 < quadraticBinomialScale d z) :
    quadraticBinomialAmplitude d z ^ 2 + ‖d / (quadraticBinomialScale d z : ℂ)‖ ≤ 1 := by
  rw [quadratic_binomial_amplitude_sq d z hB, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  apply le_of_eq
  calc
    _ = (‖d‖ + ‖z‖/2) / quadraticBinomialScale d z := by ring
    _ = 1 := div_self (ne_of_gt hB)

/-- The phase and amplitude yield the requested coefficient, including z=0. -/
theorem quadratic_binomial_coefficient (d z : ℂ) (hB : 0 < quadraticBinomialScale d z) :
    2*(quadraticBinomialAmplitude d z : ℂ)^2*quadraticBinomialPhase z =
      z / (quadraticBinomialScale d z : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, quadraticBinomialPhase]
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have hB' : (quadraticBinomialScale d z : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  rw [← Complex.ofReal_pow, quadratic_binomial_amplitude_sq d z hB]
  push_cast
  unfold quadraticBinomialPhase
  field_simp

/-- Both target coefficients carry the same positive normalization. -/
theorem reentered_target_div {S : Type} [Fintype S] [DecidableEq S]
    (d z b : ℂ) (A : Bool → Matrix S S ℂ) :
    reenteredQuadraticTarget (d/b) (z/b) A = b⁻¹ • reenteredQuadraticTarget d z A := by
  simp [reenteredQuadraticTarget, div_eq_mul_inv, smul_add, smul_smul, mul_comm]

end QuantumAlgorithmResearch.MultivarNorm

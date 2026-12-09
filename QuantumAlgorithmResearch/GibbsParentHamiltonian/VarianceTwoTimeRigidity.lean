import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockFourthMoment

/-! There is no freedom to adjust the two fixed times while preserving cubic
exactness for the physical clock. A model-dependent gap correction therefore
cannot be interpreted as a second distinct universal Gaussian rule. -/
open MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Two ordered real sample points matching the true first three moments are
the variance pair. Positivity of the weights is a conclusion of these identities. -/
theorem varianceClock_twoTime_unique {a b p : ℝ} (hab : a<b)
    (h1 : p*a+(1-p)*b=∫u : ℝ, u ∂physicalConvolvedTimeLaw 1)
    (h2 : p*a^2+(1-p)*b^2=∫u : ℝ, u^2 ∂physicalConvolvedTimeLaw 1)
    (h3 : p*a^3+(1-p)*b^3=∫u : ℝ, u^3 ∂physicalConvolvedTimeLaw 1) :
    a = -varianceClockRadius ∧ b = varianceClockRadius ∧ p=1/2 := by
  rw [varianceClock_unit_mean] at h1
  rw [varianceClock_unit_second] at h2
  rw [varianceClock_unit_third] at h3
  have hp : a*b = -(3/16) := by linear_combination (a+b)*h1 - h2
  have hsum : a+b=0 := by
    linear_combination (16/3:ℝ)*(h3 - (a+b)*h2 + a*b*h1)
  have hb : b=varianceClockRadius := by
    have hbpos : 0<b := by linarith
    have hr := varianceClockRadius_pos
    have hs : b^2 = varianceClockRadius^2 := by rw [varianceClockRadius_sq]; nlinarith only [hp,congrArg (fun t : ℝ => t*b) hsum]
    nlinarith [sq_nonneg (b-varianceClockRadius),
      mul_self_inj_of_nonneg hbpos.le hr.le |>.mp (by nlinarith only [hs])]
  refine ⟨by linarith, hb, ?_⟩
  have h : (2*p-1)*b=0 := by linear_combination p*hsum-h1
  rcases mul_eq_zero.mp h with h|h
  · linarith
  · linarith [varianceClockRadius_pos]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

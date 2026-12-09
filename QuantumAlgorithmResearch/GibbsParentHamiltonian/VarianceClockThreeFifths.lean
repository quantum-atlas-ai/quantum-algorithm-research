import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockTiltedCap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockPeanoNumerics
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalClockCoshMoment

/-! Specialization to the two certified tilts of the true physical clock. -/
open MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- No moment hypotheses: the two cosh integrals use the verified Gaussian--sech
MGF. The bracket matches the rational enclosure in the 350*x^4 budget. -/
theorem varianceClockHermiteDefect_threeFifths {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hi : Integrable f (physicalConvolvedTimeLaw 1)) {A : ℝ} (hA : 0 ≤ A)
    (h4 : ∀ u, |iteratedDeriv 4 f u| ≤ A*Real.exp ((3/5)*|u|)) :
    |varianceClockHermiteDefect f| ≤ A *
      (varianceClockAnalyticJ (3/5) + (1/10)*(5/1536) +
        (varianceClockAnalyticJ (6/5) - 5/1536)/(8*(1/10))) := by
  have h1 : |(3/5:ℝ)| < 2*Real.pi := by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]
  have h2 : |2*(3/5:ℝ)| < 2*Real.pi := by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]
  have h := varianceClockHermiteDefect_abs_le_tilted (c:=3/5) (η:=1/10) hf hi hA (by norm_num)
    (by norm_num) (physicalClock_integrable_cosh_mul h1) (physicalClock_integrable_cosh_mul h2)
    (physicalClock_integral_cosh_mul h1) (physicalClock_integral_cosh_mul h2) h4
  simpa only [show 2*(3/5:ℝ)=6/5 by norm_num,varianceClockTiltJ,varianceClockAnalyticJ] using h

#print axioms varianceClockHermiteDefect_threeFifths
end QuantumAlgorithmResearch.GibbsParentHamiltonian

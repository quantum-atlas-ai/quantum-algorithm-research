import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExactMoment

/-!
Literal consumers of the original sech density and its exact normalized moment.
The half-mass density, normalized Fourier convention, positive-temperature
premise, and former coarse estimate remain visible in the statements.
-/

open MeasureTheory
open QuantumAlgorithmResearch.GibbsParentHamiltonian

namespace QuantumAlgorithmResearchTests.GibbsSechExactMoment

example (β t : ℝ) : sechTimeDensity β t =
    1 / (β * Real.cosh (2 * Real.pi * t / β)) := rfl

example {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, 2 * sechTimeDensity β t) = 1 :=
  integral_two_mul_sechTimeDensity hβ

example {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * |t|) :=
  sechTime_firstAbsMoment_integrable hβ

example {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2) :=
  sechTime_secondMoment_integrable hβ

example {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * Real.cos (ν * t)) =
      1 / Real.cosh (β * ν / 4) :=
  integral_two_mul_sechTimeDensity_cos hβ ν

example {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) = β ^ 2 / 16 :=
  integral_sechTime_secondMoment_eq hβ

/-- Removing the normalization factor two halves the exact moment. -/
example {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, sechTimeDensity β t * t ^ 2) = β ^ 2 / 32 := by
  have h := integral_sechTime_secondMoment_eq hβ
  simp_rw [mul_assoc] at h
  rw [integral_const_mul] at h
  linarith

example : (∫ t : ℝ, (2 * sechTimeDensity 4 t) * t ^ 2) = 1 := by
  rw [integral_sechTime_secondMoment_eq (by norm_num : (0 : ℝ) < 4)]
  norm_num

example {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤ 4 * β ^ 2 / Real.pi ^ 2 :=
  integral_sechTime_secondMoment_le hβ

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.sechTime_firstAbsMoment_integrable
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.integral_two_mul_sechTimeDensity_cos
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.integral_sechTime_secondMoment_eq

end QuantumAlgorithmResearchTests.GibbsSechExactMoment

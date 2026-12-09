import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExactMoment

/-!
# Even-time integration for the original physical DLL source

Reflection preserves the actual half-mass sech density. Averaging the two
time directions therefore leaves the complete damped source unchanged.
The quadratic comparison consumes the exact normalized second moment and
requires no sign assumption on the two scalar coefficients.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

@[simp] theorem sechTimeDensity_neg (β t : ℝ) :
    sechTimeDensity β (-t) = sechTimeDensity β t := by
  simp only [sechTimeDensity, mul_neg, neg_div, Real.cosh_neg]

/-- Reflection of a weighted integrable function keeps the original density. -/
theorem sechTime_reflected_integrable (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f t)) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f (-t)) := by
  simpa only [sechTimeDensity_neg] using hf.comp_neg

/-- Reflection changes neither the normalization nor the integral. -/
theorem integral_sechTime_reflection (β : ℝ) (f : ℝ → ℝ) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * f (-t)) =
      ∫ t : ℝ, (2 * sechTimeDensity β t) * f t := by
  simpa only [sechTimeDensity_neg] using
    integral_neg_eq_self (fun t : ℝ => (2 * sechTimeDensity β t) * f t) volume

theorem sechTime_evenAverage_integrable (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f t)) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * ((f t + f (-t)) / 2)) := by
  convert (hf.add (sechTime_reflected_integrable β f hf)).mul_const (1 / 2 : ℝ) using 1
  ext t
  simp only [Pi.add_apply]
  ring

/-- The exact even average identity, with weighted integrability discharged explicitly. -/
theorem integral_sechTime_evenAverage (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * f t)) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * ((f t + f (-t)) / 2)) =
      ∫ t : ℝ, (2 * sechTimeDensity β t) * f t := by
  have heq : (fun t : ℝ => (2 * sechTimeDensity β t) * ((f t + f (-t)) / 2)) =
      fun t : ℝ => ((2 * sechTimeDensity β t) * f t +
        (2 * sechTimeDensity β t) * f (-t)) * (1 / 2) := by
    funext t
    ring
  rw [heq, integral_mul_const,
    integral_add hf (sechTime_reflected_integrable β f hf),
    integral_sechTime_reflection]
  ring

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The full physical DLL damped source is its even-time average. -/
theorem physicalDllDampedEnergy_eq_sechEvenAverage
    {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (X : Operator D) :
    physicalDllDampedEnergy H hH β A X = ∫ t : ℝ, (2 * sechTimeDensity β t) *
      ((physicalDllTimePlainEnergy H hH β t A X +
        physicalDllTimePlainEnergy H hH β (-t) A X) / 2) := by
  rw [integral_sechTime_evenAverage β (fun t => physicalDllTimePlainEnergy H hH β t A X)
    (physicalDllTimePlainEnergy_sech_integrable hβ H hH A X)]
  exact physicalDllDampedEnergy_eq_sechAverage hβ H hH A X

/-- Integrate an even quadratic estimate using the exact normalized physical moment. -/
theorem physicalDllDampedEnergy_le_of_evenTimeQuadratic
    {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (a b : ℝ)
    (htime : ∀ t : ℝ, ∀ X : Operator D,
      (physicalDllTimePlainEnergy H hH β t A X +
        physicalDllTimePlainEnergy H hH β (-t) A X) / 2 ≤
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X)
    (X : Operator D) :
    physicalDllDampedEnergy H hH β A X ≤
      (a + b * (β ^ 2 / 16)) * physicalDllPlainEnergy H hH β A X := by
  rw [physicalDllDampedEnergy_eq_sechEvenAverage hβ H hH A X]
  calc
    _ ≤ ∫ t : ℝ, (2 * sechTimeDensity β t) *
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X := by
      apply integral_mono
        (sechTime_evenAverage_integrable β (fun t => physicalDllTimePlainEnergy H hH β t A X)
          (physicalDllTimePlainEnergy_sech_integrable hβ H hH A X))
        (sechTime_quadratic_integrable hβ (sechTime_secondMoment_integrable hβ) a b _)
      intro t
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (htime t X)
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    _ = _ := by
      rw [integral_sechTime_quadratic hβ (sechTime_secondMoment_integrable hβ),
        integral_sechTime_secondMoment_eq hβ]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

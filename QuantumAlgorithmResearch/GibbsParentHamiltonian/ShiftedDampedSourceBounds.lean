module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechConvolutionBounds
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Shifted complete DLL source bounds from the physical sech density

The paired time shifts are compared before Gaussian averaging. Translation
invariance of Lebesgue measure keeps every finite Gram cross term and the
original half-mass convention. These bounds concern arbitrary finite
sources and every complex input, not a compressed physical subspace.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Composition of common real-time phases retains all frequency labels. -/
theorem bohrPhasedFamily_add_time (ν : ι → ℝ) (s t : ℝ) (A : ι → Operator D) :
    bohrPhasedFamily ν s (bohrPhasedFamily ν t A) = bohrPhasedFamily ν (s + t) A := by
  funext a
  simp only [bohrPhasedFamily, smul_smul, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Actual normalized sech integrability for the full phased plain form. -/
theorem dllPlainTime_sech_integrable {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) := by
  have h := (wplainForm_sechPhased_integrable hβ
    (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X).re
  change Integrable (fun t : ℝ =>
    (((2 * sechTimeDensity β t : ℝ) : ℂ) *
      dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) at h
  simpa only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Translating the density preserves integrability of the actual source. -/
theorem dllPlainTime_shiftedSech_integrable {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β (t - s)) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) := by
  have h := (dllPlainTime_sech_integrable hβ ρ ν (bohrPhasedFamily ν s A) X).comp_sub_right s
  simpa only [bohrPhasedFamily_add_time, sub_add_cancel] using h

/-- A phase shift of the complete source is exactly a shift of the density. -/
theorem dllDamped_phased_eq_shiftedSech {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re =
      ∫ t : ℝ, (2 * sechTimeDensity β (t - s)) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re := by
  rw [dllGaussianDampedForm_re_eq_sechAverage hβ]
  simp only [bohrPhasedFamily_add_time]
  simpa only [add_sub_cancel_right] using
    integral_add_right_eq_self (fun t : ℝ => (2 * sechTimeDensity β (t - s)) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) s

/-- Pairing two opposite source phases retains the original physical mass. -/
theorem dllDamped_phased_pair_eq_integral {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 =
      ∫ t : ℝ, (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re := by
  rw [dllDamped_phased_eq_shiftedSech hβ, dllDamped_phased_eq_shiftedSech hβ]
  rw [← integral_add (dllPlainTime_shiftedSech_integrable hβ ρ ν A X s)
    (dllPlainTime_shiftedSech_integrable hβ ρ ν A X (-s)), ← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by simp only [sub_neg_eq_add]; ring

/-- Integrability of the paired shifted source, with no input positivity premise. -/
theorem dllPlainTime_pairedSech_integrable {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    Integrable (fun t : ℝ => (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) *
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) := by
  have h := ((dllPlainTime_shiftedSech_integrable hβ ρ ν A X s).add
    (dllPlainTime_shiftedSech_integrable hβ ρ ν A X (-s))).div_const 2
  convert h using 1
  funext t
  simp only [Pi.add_apply, sub_neg_eq_add]
  ring

/-- Paired source upper bound, valid at every real shift and every complex input. -/
theorem dllDamped_phased_pair_le_cosh {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 ≤
      Real.cosh (2 * Real.pi * s / β) * (dllGaussianDampedForm β ρ ν A X).re := by
  rw [dllDamped_phased_pair_eq_integral hβ,
    dllGaussianDampedForm_re_eq_sechAverage hβ, ← integral_const_mul]
  apply integral_mono (dllPlainTime_pairedSech_integrable hβ ρ ν A X s)
    ((dllPlainTime_sech_integrable hβ ρ ν A X).const_mul _)
  intro t
  have hd := sechTimeDensity_pair_le hβ t s
  have hf := dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν t A) X
  nlinarith [mul_le_mul_of_nonneg_right hd hf]

/-- Paired source lower bound, again retaining every coherent frequency group. -/
theorem sech_mul_dllDamped_le_phased_pair {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) (s : ℝ) :
    (1 / Real.cosh (2 * Real.pi * s / β)) * (dllGaussianDampedForm β ρ ν A X).re ≤
      ((dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re +
        (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν (-s) A) X).re) / 2 := by
  rw [dllDamped_phased_pair_eq_integral hβ,
    dllGaussianDampedForm_re_eq_sechAverage hβ, ← integral_const_mul]
  apply integral_mono ((dllPlainTime_sech_integrable hβ ρ ν A X).const_mul _)
    (dllPlainTime_pairedSech_integrable hβ ρ ν A X s)
  intro t
  have hd := sech_le_sechTimeDensity_pair hβ t s
  have hf := dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν t A) X
  nlinarith [mul_le_mul_of_nonneg_right hd hf]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

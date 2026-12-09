module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeEvolution
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechFourier
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# The actual sech time integral of the complete physical source

The frequency-domain damped form is exactly the Lebesgue integral of the
phased plain form against `2 * sechTimeDensity`. The latter is a probability
density because the original physical density has mass `1/2`, already also
present in the plain source. Full finite Gram sums, repeated frequencies,
arbitrary complex matrix inputs, and the complete normalized `3n` local
Pauli family are retained.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

section FiniteSechGram

variable {D : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem bohrPhasedFamily_at_zero (ν : ι → ℝ) (A : ι → Operator D) :
    bohrPhasedFamily ν 0 A = A := by
  funext a
  simp [bohrPhasedFamily, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]

theorem continuous_wplainForm_bohrPhased (w : ι → ι → ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Continuous (fun t : ℝ => Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X) := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul,
    hsInner_bohrPhase]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
  fun_prop

private theorem wplainForm_sechPhased_expand (β t : ℝ)
    (w : ι → ι → ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    ((2 * sechTimeDensity β t : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X =
      ∑ a, ∑ b, (w a b : ℂ) *
        ((sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b - ν a) t) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X) := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul,
    hsInner_bohrPhase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Integrability is proved entry by entry for the full finite Gram matrix. -/
theorem wplainForm_sechPhased_integrable {β : ℝ} (hβ : 0 < β)
    (w : ι → ι → ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => ((2 * sechTimeDensity β t : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X) := by
  classical
  simp_rw [wplainForm_sechPhased_expand]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact ((integrable_sechTimeDensity_bohrPhase hβ (ν b - ν a)).const_mul
    (w a b : ℂ)).mul_const _

/-- The actual sech time integral, for arbitrary real finite source weights. -/
theorem wdampedForm_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (w : ι → ι → ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X = ∫ t : ℝ,
      ((2 * sechTimeDensity β t : ℝ) : ℂ) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X := by
  classical
  simp_rw [wplainForm_sechPhased_expand]
  have hi (a b : ι) : Integrable (fun t : ℝ => (w a b : ℂ) *
      ((sechTimeDensity β t : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b - ν a) t) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A a) X) (parentFactor ρ (A b) X)) :=
    ((integrable_sechTimeDensity_bohrPhase hβ (ν b - ν a)).const_mul
      (w a b : ℂ)).mul_const _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b,
    integral_mul_const, integral_const_mul, integral_sechTimeDensity_bohrPhase hβ]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show ν b - ν a = -(ν a - ν b) by ring, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  push_cast
  ring

theorem wdampedForm_re_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (w : ι → ι → ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm w β ρ ν A X).re = ∫ t : ℝ,
      (2 * sechTimeDensity β t) * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X).re := by
  have h := congrArg Complex.re (wdampedForm_eq_sechAverage hβ w ρ ν A X)
  have hre := Complex.reCLM.integral_comp_comm
    (wplainForm_sechPhased_integrable hβ w ρ ν A X)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

theorem dllGaussianDampedForm_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    dllGaussianDampedForm β ρ ν A X = ∫ t : ℝ,
      ((2 * sechTimeDensity β t : ℝ) : ℂ) *
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X :=
  wdampedForm_eq_sechAverage hβ _ ρ ν A X

end FiniteSechGram

section CompleteFiniteSechGram

variable {D : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]

/-- An arbitrary complete outer proposal sum, still allowing arbitrary real weights. -/
theorem sum_wdampedForm_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (w : P → ι → ι → ℝ) (ρ : Operator D) (ν : P → ι → ℝ)
    (A : P → ι → Operator D) (X : Operator D) :
    (∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w p) β ρ (ν p) (A p) X) =
      ∫ t : ℝ, ((2 * sechTimeDensity β t : ℝ) : ℂ) *
        ∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X := by
  classical
  simp_rw [wdampedForm_eq_sechAverage hβ, Finset.mul_sum]
  rw [integral_finsetSum _ fun p _ =>
    wplainForm_sechPhased_integrable hβ (w p) ρ (ν p) (A p) X]

theorem sum_wplainForm_sechPhased_re_integrable {β : ℝ} (hβ : 0 < β)
    (w : P → ι → ι → ℝ) (ρ : Operator D) (ν : P → ι → ℝ)
    (A : P → ι → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X).re) := by
  classical
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun p _ => ?_
  have h := (wplainForm_sechPhased_integrable hβ (w p) ρ (ν p) (A p) X).re
  change Integrable (fun t : ℝ => (((2 * sechTimeDensity β t : ℝ) : ℂ) *
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X).re) at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

theorem sum_wdampedForm_re_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (w : P → ι → ι → ℝ) (ρ : Operator D) (ν : P → ι → ℝ)
    (A : P → ι → Operator D) (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w p) β ρ (ν p) (A p) X).re) =
      ∫ t : ℝ, (2 * sechTimeDensity β t) *
        ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X).re := by
  classical
  simp_rw [wdampedForm_re_eq_sechAverage hβ, Finset.mul_sum]
  have hi (p : P) : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X).re) := by
    have h := (wplainForm_sechPhased_integrable hβ (w p) ρ (ν p) (A p) X).re
    change Integrable (fun t : ℝ => (((2 * sechTimeDensity β t : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (bohrPhasedFamily (ν p) t (A p)) X).re) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  rw [integral_finsetSum _ fun p _ => hi p]

end CompleteFiniteSechGram

section CompletePhysicalSechSource

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The complete proposal sum is integrable before any use of a comparison. -/
theorem physicalDllTimePlainEnergy_sech_integrable {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      physicalDllTimePlainEnergy H hH β t A X) := by
  exact sum_wplainForm_sechPhased_re_integrable hβ
    (fun (_ : P) a b => dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
      dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (fun _ => hermPhysicalBohrFrequencies H hH)
    (fun p => hermPhysicalBohrFamily H hH (A p)) X

/-- Exact original-coordinate time integral of the full physical DLL source. -/
theorem physicalDllDampedEnergy_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X =
      ∫ t : ℝ, (2 * sechTimeDensity β t) * physicalDllTimePlainEnergy H hH β t A X := by
  exact sum_wdampedForm_re_eq_sechAverage hβ
    (fun (_ : P) a b => dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
      dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (fun _ => hermPhysicalBohrFrequencies H hH)
    (fun p => hermPhysicalBohrFamily H hH (A p)) X

end CompletePhysicalSechSource

/-- All `3n` normalized physical Pauli proposals, the same total-H Gibbs weight,
and every original complex matrix input. The density displayed here has mass 1. -/
theorem physicalDllDampedEnergy_eq_sechWeightedGradient_all_inputs
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      (1 / (6 * (n : ℝ))) * ∫ t : ℝ,
        (2 * sechTimeDensity β t) * physicalPauliFilteredGradient n H hH β
          (physicalRealTimeEvolution H hH (-t)
            (thermalUnSandwich (hermGibbs H hH β) X)) := by
  rw [physicalDllDampedEnergy_eq_sechAverage hβ]
  simp_rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by ring

/-- The same exact identity in the original mass-`1/2` convention. -/
theorem physicalDllDampedEnergy_eq_halfMassSechGradient_all_inputs
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      (1 / (3 * (n : ℝ))) * ∫ t : ℝ,
        sechTimeDensity β t * physicalPauliFilteredGradient n H hH β
          (physicalRealTimeEvolution H hH (-t)
            (thermalUnSandwich (hermGibbs H hH β) X)) := by
  rw [physicalDllDampedEnergy_eq_sechWeightedGradient_all_inputs hn hβ]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian

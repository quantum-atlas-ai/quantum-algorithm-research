module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechTimeSource
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# The actual sech-damped CKG source has the same Gibbs kernel

The time-average identity used here is the proved Fourier transform of the
original mass-`1/2` sech density. Its normalized positive average, together
with continuity and integrability, recovers the plain form at time zero.
The reverse implication retains complete equal-frequency groups and every
cross term. No phase-kernel PSD or Fourier identity is assumed as an input.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

section FiniteCkgSources

variable {D : ℕ} {ι : Type*} [Fintype ι]

theorem continuous_ckgSourcePlainForm_bohrPhased
    (β : ℝ) (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Continuous (fun t : ℝ =>
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) :=
  Complex.continuous_re.comp (continuous_wplainForm_bohrPhased
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b)) ρ ν A X)

theorem ckgSourcePlainForm_sechPhased_re_integrable {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) := by
  have h := (wplainForm_sechPhased_integrable hβ
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b)) ρ ν A X).re
  change Integrable (fun t : ℝ =>
    (((2 * sechTimeDensity β t : ℝ) : ℂ) *
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

/-- The physical CKG source with the original sech density and its exact mass. -/
theorem ckgSourceDampedForm_re_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = ∫ t : ℝ,
      (2 * sechTimeDensity β t) *
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re :=
  wdampedForm_re_eq_sechAverage hβ
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b)) ρ ν A X

theorem ckgSourceDampedForm_re_nonneg {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re := by
  rw [ckgSourceDampedForm_re_eq_sechAverage hβ]
  exact integral_nonneg fun t => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    (ckgSourcePlainForm_re_nonneg hβ ρ ν (bohrPhasedFamily ν t A) X)

/-- A zero frequency-group factor remains zero under any common real-time phase. -/
theorem ckgSourcePlainForm_bohrPhased_eq_zero {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) (t : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 := by
  apply (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν
    (bohrPhasedFamily ν t A) X).mpr
  intro v
  have hv := (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mp hzero v
  change parentFactor ρ
    (ckgFrequencyGroup ν (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) t • A a) v) X = 0
  rw [ckgFrequencyGroup_smul_frequency ν A (fun r => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase r t) v,
    Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hv, smul_zero]

/-- For the actual CKG weights, damping changes neither the complete finite source kernel
nor its treatment of repeated Bohr frequencies. -/
theorem ckgSourceDampedForm_eq_zero_iff_plain {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = 0 ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 := by
  constructor
  · intro hzero
    let f : ℝ → ℝ := fun t => (2 * sechTimeDensity β t) *
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν (bohrPhasedFamily ν t A) X).re
    have hc : Continuous f :=
      (continuous_const.mul (sechTimeDensity_continuous hβ)).mul
        (continuous_ckgSourcePlainForm_bohrPhased β ρ ν A X)
    have hnn : 0 ≤ f := fun t => mul_nonneg
      (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
      (ckgSourcePlainForm_re_nonneg hβ ρ ν (bohrPhasedFamily ν t A) X)
    have hi : Integrable f := ckgSourcePlainForm_sechPhased_re_integrable hβ ρ ν A X
    have hzint : ∫ t : ℝ, f t = 0 :=
      (ckgSourceDampedForm_re_eq_sechAverage hβ ρ ν A X).symm.trans hzero
    have hz := Qatlib.Concepts.GibbsSource.CkgBounds.continuous_nonneg_integral_eq_zero hc hnn hi hzint
    have ht := congrFun hz 0
    dsimp only [f] at ht
    have hd : 2 * sechTimeDensity β 0 ≠ 0 :=
      ne_of_gt (mul_pos two_pos (sechTimeDensity_pos hβ 0))
    have hp := (mul_eq_zero.mp ht).resolve_left hd
    simpa only [bohrPhasedFamily_at_zero] using hp
  · intro hzero
    rw [ckgSourceDampedForm_re_eq_sechAverage hβ]
    have ht (t : ℝ) := ckgSourcePlainForm_bohrPhased_eq_zero hβ ρ ν A X hzero t
    simp only [ht, mul_zero, integral_zero]

end FiniteCkgSources

section CompletePhysicalCkgSources

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The full physical CKG source, with all proposals and the same actual spectral data. -/
theorem physicalCkgDampedEnergy_eq_sechAverage {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X = ∫ t : ℝ,
      (2 * sechTimeDensity β t) * ∑ p,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH)
          (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
            (hermPhysicalBohrFamily H hH (A p))) X).re :=
  sum_wdampedForm_re_eq_sechAverage hβ
    (fun (_ : P) a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (fun _ => hermPhysicalBohrFrequencies H hH)
    (fun p => hermPhysicalBohrFamily H hH (A p)) X

theorem physicalCkgDampedEnergy_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ physicalCkgDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy
  exact Finset.sum_nonneg fun p _ => ckgSourceDampedForm_re_nonneg hβ
    (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X

/-- The complete physical source retains exactly the same zero-energy set under damping. -/
theorem physicalCkgDampedEnergy_eq_zero_iff_plain
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X = 0 ↔
      physicalCkgPlainEnergy H hH β A X = 0 := by
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      ckgSourceDampedForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      ckgSourcePlainForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)]
  simp_rw [ckgSourceDampedForm_eq_zero_iff_plain hβ]

end CompletePhysicalCkgSources

/-- The original complete normalized Pauli CKG damped source has the unique Gibbs line. -/
theorem physicalLocalPauliCkgDampedEnergy_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  rw [physicalCkgDampedEnergy_eq_zero_iff_plain H hH hβ,
    physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X]

theorem physicalLocalPauliCkgDampedEnergy_pos_off_gibbs {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hne : physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≠ 0 := by
    intro hzero
    exact hX ((physicalLocalPauliCkgDampedEnergy_eq_zero_iff hn H hH hβ X).mp hzero)
  exact lt_of_le_of_ne (physicalCkgDampedEnergy_nonneg H hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) (Ne.symm hne)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

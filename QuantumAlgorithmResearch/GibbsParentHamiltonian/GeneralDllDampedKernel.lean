module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# The general damped DLL kernel without any commuting hypothesis

For an arbitrary finite Hermitian Hamiltonian, the positive original sech
density forces the zero damped DLL form to vanish against *every* real-time
phase, not only at time zero. Averaging that pointwise vanishing against the
Gaussian phase measure identifies a zero Gaussian DLL damped form with a zero
CKG plain source form at the level of each finite source, both directions,
with repeated Bohr frequencies fully retained. The existing commuting-free
CKG zero-energy characterization of the complete normalized local-Pauli
family then gives the same Gibbs square-root line for the physical damped DLL
energy and its parent operator, with no commutativity assumption, for every
`n > 0` and `β > 0`.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

section GeneralFiniteSource

variable {ι : Type*} [Fintype ι]

/-- A zero damped form forces the phased Gaussian DLL plain form to vanish at
every real time, since the positive continuous sech average of a nonnegative
continuous integrand vanishes identically. -/
theorem dllGaussianPlainForm_phased_re_eq_zero_of_damped_re_eq_zero
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (dllGaussianDampedForm β ρ ν A X).re = 0) (t : ℝ) :
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 := by
  let f : ℝ → ℝ := fun t => (2 * sechTimeDensity β t) *
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re
  have hc : Continuous f :=
    (continuous_const.mul (sechTimeDensity_continuous hβ)).mul
      (Complex.continuous_re.comp (continuous_wplainForm_bohrPhased
        (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X))
  have hnn : 0 ≤ f := fun t => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    (dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν t A) X)
  have hi : Integrable f := by
    have h := (wplainForm_sechPhased_integrable hβ
      (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X).re
    change Integrable (fun t : ℝ =>
      (((2 * sechTimeDensity β t : ℝ) : ℂ) *
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  have hzint : ∫ t : ℝ, f t = 0 :=
    (dllGaussianDampedForm_re_eq_sechAverage hβ ρ ν A X).symm.trans hzero
  have hz := congrFun (Qatlib.Concepts.GibbsSource.CkgBounds.continuous_nonneg_integral_eq_zero hc hnn hi hzint) t
  dsimp only [f] at hz
  have hd : 2 * sechTimeDensity β t ≠ 0 :=
    ne_of_gt (mul_pos two_pos (sechTimeDensity_pos hβ t))
  exact (mul_eq_zero.mp hz).resolve_left hd

/-- Forward implication: a zero Gaussian DLL damped form has a zero CKG plain
source form, because the CKG plain form is the Gaussian average of exactly the
pointwise-vanishing phased plain forms. -/
theorem ckgSourcePlainForm_re_eq_zero_of_dllGaussianDampedForm
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (dllGaussianDampedForm β ρ ν A X).re = 0) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 := by
  have hpt : ∀ t : ℝ,
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 :=
    dllGaussianPlainForm_phased_re_eq_zero_of_damped_re_eq_zero hβ ρ ν A X hzero
  have hint := dllGaussianPlainForm_bohrPhased_integrable β ρ ν A X
  rw [ckgSourcePlainForm_eq_gaussianAverage β ρ ν A X]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : (∫ t, dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X
      ∂ckgPhaseMeasure β).re =
      ∫ t, (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re
      ∂ckgPhaseMeasure β := (integral_re hint).symm
  rw [hre]
  simp only [hpt, integral_zero, mul_zero]

/-- Reverse implication: a zero CKG plain source form has a zero Gaussian DLL
damped form. The existing strict frequency-group characterization kills the
parent factor of every phased filtered Bohr sum, the rank-one identity turns
this into the pointwise vanishing of every phased plain form, and the damped
form is the positive sech average of those functions. -/
theorem dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) :
    (dllGaussianDampedForm β ρ ν A X).re = 0 := by
  have hgroups := (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mp hzero
  have hF : ∀ t : ℝ,
      parentFactor ρ (filteredBohrSum (dllGaussianFilter β) ν (bohrPhasedFamily ν t A)) X = 0 := by
    intro t
    have hop : (∑ a, (dllGaussianFilter β (ν a) : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) t • A a)) =
        ∑ v : ckgFrequencyType ν, ((dllGaussianFilter β (v : ℝ) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t) •
          ckgFrequencyGroup ν A v := by
      simp only [smul_smul]
      rw [← ckgFrequencyGroup_weightedSum ν A
        (fun r => (dllGaussianFilter β r : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase r t)]
    unfold filteredBohrSum bohrPhasedFamily
    rw [hop, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum]
    apply Finset.sum_eq_zero
    intro v _
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hgroups v, smul_zero]
  have hpt : ∀ t : ℝ,
      dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X = 0 := by
    intro t
    rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered (dllGaussianFilter β) ν ρ
      (bohrPhasedFamily ν t A) X, hF t]
    simp [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left]
  have hptr : ∀ t : ℝ,
      (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 :=
    fun t => by rw [hpt t]; rfl
  rw [dllGaussianDampedForm_re_eq_sechAverage hβ ρ ν A X]
  simp only [hptr, mul_zero, integral_zero]

/-- Complete general finite-source equivalence, with repeated Bohr frequencies
retained: the Gaussian DLL damped form and the CKG plain source form have the
same zero set. -/
theorem dllGaussianDampedForm_re_eq_zero_iff_ckgSourcePlainForm_re_eq_zero
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    (dllGaussianDampedForm β ρ ν A X).re = 0 ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 :=
  ⟨ckgSourcePlainForm_re_eq_zero_of_dllGaussianDampedForm hβ ρ ν A X,
   dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm hβ ρ ν A X⟩

end GeneralFiniteSource

section PhysicalEnergies

variable {P : Type*} [Fintype P]

/-- For any actual Hermitian Hamiltonian and any proposal family, the physical
damped DLL energy and the physical CKG plain energy have the same zero set. -/
theorem physicalDllDampedEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X = 0 ↔
      physicalCkgPlainEnergy H hH β A X = 0 := by
  constructor
  · intro hzero
    unfold physicalDllDampedEnergy at hzero
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
        dllGaussianDampedForm_re_nonneg hβ (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)).mp hzero
    unfold physicalCkgPlainEnergy
    apply Finset.sum_eq_zero
    intro p hp
    exact ckgSourcePlainForm_re_eq_zero_of_dllGaussianDampedForm hβ (hermGibbs H hH β)
      (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X (hterms p hp)
  · intro hzero
    unfold physicalCkgPlainEnergy at hzero
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
        ckgSourcePlainForm_re_nonneg hβ (hermGibbs H hH β)
          (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)).mp hzero
    unfold physicalDllDampedEnergy
    apply Finset.sum_eq_zero
    intro p hp
    exact dllGaussianDampedForm_re_eq_zero_of_ckgSourcePlainForm hβ (hermGibbs H hH β)
      (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X (hterms p hp)

end PhysicalEnergies

section CompleteLocalPauliFamily

/-- **Main theorem.** The zero-energy space of the complete physical damped
DLL source with the full original normalized `3n` local-Pauli proposals is
exactly the Gibbs square-root line, for every `n > 0`, `β > 0`, and every
finite Hermitian Hamiltonian. No commutativity hypothesis is used. -/
theorem physicalLocalPauliDllDampedEnergy_eq_zero_iff
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    exact (physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X).mp
      ((physicalDllDampedEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
        H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X).mp hzero)
  · rintro ⟨c, rfl⟩
    rw [physicalDllDampedEnergy_eq_parentOp, physicalDllDampedParentOp_smul_gibbsRoot]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Every vector outside the Gibbs line has strictly positive damped DLL
energy. This is a pointwise assertion, not a quantitative spectral-gap
estimate. -/
theorem physicalLocalPauliDllDampedEnergy_pos_off_gibbs
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hne : physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≠ 0 := by
    intro hzero
    exact hX ((physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X).mp hzero)
  exact lt_of_le_of_ne (physicalDllDampedEnergy_nonneg H hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) (Ne.symm hne)

/-- The kernel of the complete physical damped DLL parent operator, with no
commuting hypothesis, is the Gibbs square-root line. -/
theorem physicalLocalPauliDllDampedParentOp_eq_zero_iff
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X).mp
    rw [physicalDllDampedEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalDllDampedParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

theorem physicalLocalPauliDllDampedParentOp_ker
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliDllDampedParentOp_eq_zero_iff hn H hH hβ X,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

end CompleteLocalPauliFamily

end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
The general damped-kernel/spectrum declarations are imported from the
canonical parallel implementation `GeneralDllDampedKernel`; this module retains
its distinct transport and comparison consumers. Both source histories are
preserved in the unified research branch.

# The complete physical damped DLL kernel without commuting assumptions

The commuting conjugate hypothesis is removed from the actual complete damped
DLL energy kernel. A zero damped energy forces the phased plain form to
vanish in real part at every real time (not only at zero), by the same
continuity and positivity argument as the time-zero version. The Gaussian
transfer identity then forces each complete CKG plain source term to vanish,
and the existing strict local-Pauli CKG kernel theorem, which needs no
commutativity, recovers the Gibbs square-root line. The reverse direction is
actual DLL frustration freeness. A general finite-source zero equivalence
between the damped DLL form and the CKG plain form is included; repeated
frequencies and their cross terms are retained throughout. No statement
asserts a scalar kernel for a general plain DLL form.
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

/-- A zero positive sech average forces the phased plain form to vanish in
real part at every real time, for arbitrary finite frequencies, components
and proposals. -/
theorem dllGaussianPlainForm_bohrPhased_re_eq_zero_of_dampedForm_re_eq_zero
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (dllGaussianDampedForm β ρ ν A X).re = 0) (t : ℝ) :
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re = 0 := by
  let f : ℝ → ℝ := fun s => (2 * sechTimeDensity β s) *
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν s A) X).re
  have hc : Continuous f :=
    (continuous_const.mul (sechTimeDensity_continuous hβ)).mul
      (Complex.continuous_re.comp (continuous_wplainForm_bohrPhased
        (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X))
  have hnn : 0 ≤ f := fun s => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ s).le)
    (dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν s A) X)
  have hi : Integrable f := by
    have h := (wplainForm_sechPhased_integrable hβ
      (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X).re
    change Integrable (fun s : ℝ =>
      (((2 * sechTimeDensity β s : ℝ) : ℂ) *
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν s A) X).re) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  have hzint : ∫ s : ℝ, f s = 0 :=
    (dllGaussianDampedForm_re_eq_sechAverage hβ ρ ν A X).symm.trans hzero
  have ht := congrFun (Qatlib.Concepts.GibbsSource.CkgBounds.continuous_nonneg_integral_eq_zero hc hnn hi hzint) t
  dsimp only [f] at ht
  have hd : 2 * sechTimeDensity β t ≠ 0 :=
    ne_of_gt (mul_pos two_pos (sechTimeDensity_pos hβ t))
  exact (mul_eq_zero.mp ht).resolve_left hd

/-- A zero damped DLL form forces the complete CKG plain source form to
vanish in real part, for arbitrary finite components at any positive inverse
temperature. -/
theorem ckgSourcePlainForm_re_eq_zero_of_dllDampedForm_re_eq_zero
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (dllGaussianDampedForm β ρ ν A X).re = 0) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 := by
  have hint := dllGaussianPlainForm_bohrPhased_integrable β ρ ν A X
  have h := congrArg Complex.re (ckgSourcePlainForm_eq_gaussianAverage β ρ ν A X)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre] at h
  simp only [dllGaussianPlainForm_bohrPhased_re_eq_zero_of_dampedForm_re_eq_zero
    hβ ρ ν A X hzero, integral_zero, mul_zero] at h
  exact h

/-- Phasing by one common time multiplies each equal-frequency group by a
unimodular phase, keeping all repeated-frequency cross terms. -/
theorem ckgFrequencyGroup_bohrPhasedFamily (ν : ι → ℝ) (A : ι → Operator D)
    (t : ℝ) (v : ckgFrequencyType ν) :
    ckgFrequencyGroup ν (bohrPhasedFamily ν t A) v =
      Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t • ckgFrequencyGroup ν A v := by
  classical
  unfold ckgFrequencyGroup bohrPhasedFamily
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ν a = (v : ℝ)
  · rw [if_pos h, if_pos h, ← h]
  · rw [if_neg h, if_neg h]
    simp

/-- A zero CKG plain source form forces every phased plain form to vanish
identically, through the equal-frequency groups. -/
theorem dllGaussianPlainForm_bohrPhased_eq_zero_of_ckgSourcePlainForm_re_eq_zero
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) (t : ℝ) :
    dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X = 0 := by
  have hgroups := (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ ρ ν A X).mp hzero
  have hfilt : parentFactor ρ
      (filteredBohrSum (dllGaussianFilter β) ν (bohrPhasedFamily ν t A)) X = 0 := by
    have hrew : filteredBohrSum (dllGaussianFilter β) ν (bohrPhasedFamily ν t A) =
        ∑ v : ckgFrequencyType ν,
          (((dllGaussianFilter β (v : ℝ) : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t) •
            ckgFrequencyGroup ν A v) := by
      rw [filteredBohrSum, ckgFrequencyGroup_weightedSum ν A
        (fun r => (dllGaussianFilter β r : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase r t)]
      apply Finset.sum_congr rfl
      intro a _
      rw [bohrPhasedFamily, smul_smul]
    rw [hrew, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum]
    apply Finset.sum_eq_zero
    intro v _
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hgroups v, smul_zero]
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered, hfilt]
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left]

end GeneralFiniteSource

section CompletePhysicalSource

variable {P : Type*} [Fintype P]

/-- Zero damped DLL energy forces the complete CKG plain source energy to
vanish, term by term, with no commutativity hypothesis. -/
theorem physicalCkgPlainEnergy_eq_zero_of_dllDamped_eq_zero
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D)
    (hzero : physicalDllDampedEnergy H hH β A X = 0) :
    physicalCkgPlainEnergy H hH β A X = 0 := by
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      dllGaussianDampedForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)).mp hzero
  unfold physicalCkgPlainEnergy
  apply Finset.sum_eq_zero
  intro p _
  exact ckgSourcePlainForm_re_eq_zero_of_dllDampedForm_re_eq_zero hβ
    (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X (hterm p (Finset.mem_univ p))

end CompletePhysicalSource

end QuantumAlgorithmResearch.GibbsParentHamiltonian

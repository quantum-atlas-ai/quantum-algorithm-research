import QuantumAlgorithmResearch.GibbsParentHamiltonian.PairedShellClock
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedDllNodeComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! # Finite scalar Fourier moments transport to the complete physical parent

Only differences between two nonzero Bohr components of the *same* proposal
are tested. The clock is common to all proposals. Its weights are real; no
assumption on commutation, temperature, rank, or physical quadrature error
enters the exact form identity. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {ι ξ P : Type*} [Fintype ι] [Fintype ξ] [Fintype P]

theorem fullClockSymbol_neg (β d : ℝ) : fullClockSymbol β (-d) = fullClockSymbol β d := by
  simp only [fullClockSymbol, neg_sq, mul_neg, neg_div, Real.cosh_neg]

/-- Characteristic function of the finite, unscaled parent-time rule. -/
noncomputable def finiteClockMoment (q times : ξ → ℝ) (d : ℝ) : ℂ :=
  ∑ k, (q k : ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase d (times k)

theorem ckgSourceDampedWeight_eq_fullClock (β ν μ : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν-μ) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (dllGaussianFilter β ν * dllGaussianFilter β μ/2) *
        fullClockSymbol β (μ-ν) := by
  rw [ckgSourceWeight_eq_gaussianFilter]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel fullClockSymbol
  rw [show β*(ν-μ)/4 = -(β*(μ-ν)/4) by ring, Real.cosh_neg]
  ring

private theorem sum_clock_exchange (g : ξ → ι → ι → ℂ) :
    (∑ k, ∑ i, ∑ j, g k i j) = ∑ i, ∑ j, ∑ k, g k i j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Source identity before taking real parts. The factor 1/2 inside the DLL
source and the external CKG scale are both those of the actual model. -/
theorem ckgSourceDampedForm_eq_finiteClock_of_moments
    (β : ℝ) (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (q times : ξ → ℝ)
    (hm : ∀ i j, A i ≠ 0 → A j ≠ 0 →
      finiteClockMoment q times (ν j-ν i) = (fullClockSymbol β (ν j-ν i) : ℂ))
    (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X =
      ∑ k, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * q k : ℝ) : ℂ) *
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times k) A) X := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm,
    bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase, Finset.mul_sum]
  rw [sum_clock_exchange]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : A i = 0
  · simp [hi, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  by_cases hj : A j = 0
  · simp [hj, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  rw [ckgSourceDampedWeight_eq_fullClock]
  simp only [Complex.ofReal_mul]
  rw [← hm i j hi hj, finiteClockMoment, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Arbitrary finite genuine proposal families and arbitrary complex inputs. -/
theorem physicalCkgDampedEnergy_eq_finiteDllClock_of_moments
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (q times : ξ → ℝ)
    (hm : ∀ p i j, hermPhysicalBohrFamily H hH (A p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (A p) j ≠ 0 →
      let d := hermPhysicalBohrFrequencies H hH j - hermPhysicalBohrFrequencies H hH i
      finiteClockMoment q times d = (fullClockSymbol β d : ℂ))
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times X := by
  unfold physicalCkgDampedEnergy physicalDllNodeEnergy physicalDllTimePlainEnergy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ξ))]
  apply Finset.sum_congr rfl
  intro p _
  rw [ckgSourceDampedForm_eq_finiteClock_of_moments β _ _ _ q times (hm p) X]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Exact scalar moments give equality of the two attained minimum positive
gaps of the original local-Pauli parents. No gap lower bound is assumed. -/
theorem physicalLocalPauliCkgDampedPositiveGap_eq_finiteClock_of_moments
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (q times : ξ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hm : ∀ p i j, hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) j ≠ 0 →
      let d := hermPhysicalBohrFrequencies H hH j - hermPhysicalBohrFrequencies H hH i
      finiteClockMoment q times d = (fullClockSymbol β d : ℂ)) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β =
      physicalLocalPauliDllNodePositiveGap n H hH β (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times := by
  have h := physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
    hn H hH hβ (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times (fun k => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (hq k))
    (η := 0) le_rfl (by norm_num) (fun X => by
      rw [← physicalCkgDampedEnergy_eq_finiteDllClock_of_moments H hH β _ q times hm X]
      simp)
  simpa only [sub_zero, add_zero, one_mul] using le_antisymm h.1 (by simpa using h.2)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

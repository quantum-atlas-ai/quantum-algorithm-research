import QuantumAlgorithmResearch.GibbsParentHamiltonian.ShellClockRelativeAlgebra
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! # Transfer a uniform Fourier budget to actual energies and gaps

Each proposal may have its own nonzero difference frequency. The probabilities
and physical times are shared by every proposal. The coefficient error is
measured relative to 1−φ at that frequency, not merely in absolute units. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D n : ℕ} {ι ξ P : Type*} [Fintype ι] [Fintype ξ] [Fintype P]

theorem finiteClockMoment_zero (q times : ξ → ℝ) (hm : ∑ k, q k = 1) :
    finiteClockMoment q times 0 = 1 := by
  simpa [finiteClockMoment,Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase,← Complex.ofReal_sum] using
    congrArg Complex.ofReal hm

theorem ckgSourceDamped_re_relative_shell_clock
    (β : ℝ) (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D)
    (q times : ξ → ℝ) (hm : ∑ k, q k = 1) {ω b η : ℝ} (hw : 0 < ω) (hη : 0 ≤ η)
    (hs : ∀ i j, A i ≠ 0 → A j ≠ 0 → ν j-ν i=0 ∨ ν j-ν i=ω ∨ ν j-ν i= -ω)
    (hp : finiteClockMoment q times ω = (b:ℂ)) (hn : finiteClockMoment q times (-ω) = (b:ℂ))
    (he : |b-fullClockSymbol β ω| ≤ η*(1-fullClockSymbol β ω)) :
    |(∑ k, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k)*(dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (times k) A) X).re) -
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re| ≤ η*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re := by
  let f := fun t : ℝ => (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re
  let a := fullClockSymbol β ω
  let mix := fun c : ℝ => (1+c)/2 * f 0 + (1-c)/2 * f (Real.pi/ω)
  have hf' := dllClockMultiplierForm_re_shell β ρ ν A X (finiteClockMoment q times) ω b hw hs
    (finiteClockMoment_zero q times hm) hp hn
  rw [dllClockMultiplierForm_finite] at hf'
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hf'
  have hf : (∑ k, q k * f (times k)) = mix b := hf'
  have hg' := dllClockMultiplierForm_re_shell β ρ ν A X (fun d => (fullClockSymbol β d : ℂ))
    ω a hw hs (by simp [fullClockSymbol]) rfl (congrArg Complex.ofReal (fullClockSymbol_neg β ω))
  have hg : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * mix a := by
    rw [ckgSourceDampedForm_eq_clockMultiplier]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hg']
    rfl
  have hr : |mix b-mix a| ≤ η*mix a := shellClock_scalar_relative
    (fullClockSymbol_pos_le_one β ω).1.le hη
    (dllGaussianPlainForm_re_nonneg β ρ ν _ X) (dllGaussianPlainForm_re_nonneg β ρ ν _ X) he
  change |(∑ k, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k)*f (times k)) - _| ≤ _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,hf,hg,← mul_sub,abs_mul,abs_of_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  exact (mul_le_mul_of_nonneg_left hr Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le).trans_eq (by ring)

theorem physicalCkgDampedEnergy_relative_shell_clock
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (q times : ξ → ℝ) (hm : ∑ k, q k = 1) (ω b : P → ℝ) (hw : ∀ p, 0 < ω p)
    {η : ℝ} (hη : 0 ≤ η)
    (hs : ∀ p i j, hermPhysicalBohrFamily H hH (A p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (A p) j ≠ 0 →
      let d := hermPhysicalBohrFrequencies H hH j-hermPhysicalBohrFrequencies H hH i
      d=0 ∨ d=ω p ∨ d= -(ω p))
    (hp : ∀ p, finiteClockMoment q times (ω p) = (b p:ℂ))
    (hn : ∀ p, finiteClockMoment q times (-(ω p)) = (b p:ℂ))
    (he : ∀ p, |b p-fullClockSymbol β (ω p)| ≤ η*(1-fullClockSymbol β (ω p)))
    (X : Operator D) :
    |physicalDllNodeEnergy H hH β A (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*q k) times X -
      physicalCkgDampedEnergy H hH β A X| ≤ η*physicalCkgDampedEnergy H hH β A X := by
  classical
  unfold physicalDllNodeEnergy physicalDllTimePlainEnergy physicalCkgDampedEnergy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ξ)), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
    ckgSourceDamped_re_relative_shell_clock β _ _ _ X q times hm (hw p) hη
      (hs p) (hp p) (hn p) (he p))

end QuantumAlgorithmResearch.GibbsParentHamiltonian

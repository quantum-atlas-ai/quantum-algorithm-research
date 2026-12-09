module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllParent
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-! # Exact paired physical times on a single difference-frequency shell
The hypothesis is imposed within each source, not across unrelated proposals.
The two nodes match the actual Gaussian times sech multiplier at zero and
one nonzero difference frequency. This is an exact interpolation result,
not a general two-node rule for interacting Hamiltonians. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def fullClockSymbol (β d : ℝ) : ℝ :=
  Real.exp (-(β^2*d^2)/16) / Real.cosh (β*d/4)

noncomputable def pairedShellTime (β ω : ℝ) : ℝ := Real.arccos (fullClockSymbol β ω) / ω

theorem fullClockSymbol_pos_le_one (β d : ℝ) :
    0 < fullClockSymbol β d ∧ fullClockSymbol β d ≤ 1 := by
  unfold fullClockSymbol
  refine ⟨div_pos (Real.exp_pos _) (Real.cosh_pos _), (div_le_one (Real.cosh_pos _)).mpr ?_⟩
  exact (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))).trans (Real.one_le_cosh _)

theorem pairedShellTime_cos (β ω d : ℝ) (hω : 0 < ω)
    (hd : d = 0 ∨ d = ω ∨ d = -ω) :
    Real.cos (d * pairedShellTime β ω) = fullClockSymbol β d := by
  have hv := fullClockSymbol_pos_le_one β ω
  have ht : ω * pairedShellTime β ω = Real.arccos (fullClockSymbol β ω) := by
    unfold pairedShellTime; field_simp
  have hc := Real.cos_arccos (show -1 ≤ fullClockSymbol β ω by linarith [hv.1]) hv.2
  rcases hd with h | h | h <;> subst d
  · simp [fullClockSymbol]
  · rwa [ht]
  · rw [neg_mul, Real.cos_neg, ht, hc]
    simp only [fullClockSymbol, neg_sq, mul_neg, neg_div, Real.cosh_neg]

/-- Actual damped Gram coefficient from the two equally weighted DLL times.
The DLL source factor of one half is retained exactly once. -/
theorem ckgSourceDampedWeight_eq_pairedShellCos (β ω ν μ : ℝ) (hω : 0 < ω)
    (hd : μ-ν = 0 ∨ μ-ν = ω ∨ μ-ν = -ω) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν-μ) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (dllGaussianFilter β ν * dllGaussianFilter β μ/2) *
        Real.cos ((μ-ν)*pairedShellTime β ω) := by
  rw [pairedShellTime_cos β ω _ hω hd, ckgSourceWeight_eq_gaussianFilter]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel fullClockSymbol
  rw [show β*(ν-μ)/4 = -(β*(μ-ν)/4) by ring, Real.cosh_neg]
  ring

private theorem pairedPhase_sum (d t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase d t + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase d (-t) = 2*(Real.cos (d*t) : ℂ) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  rw [mul_neg, Complex.ofReal_neg, ← Complex.two_cos, Complex.ofReal_cos]

/-- The full complex form, retaining every ordered pair with a nonzero
proposal component. No reality or diagonal-input assumption is used. -/
theorem ckgSourceDampedForm_eq_pairedShell {D : ℕ} {ι : Type*} [Fintype ι]
    (β ω : ℝ) (hω : 0 < ω) (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D)
    (hs : ∀ i j, A i ≠ 0 → A j ≠ 0 →
      ν j - ν i = 0 ∨ ν j - ν i = ω ∨ ν j - ν i = -ω) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X =
      ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC:ℂ)/2) * (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (pairedShellTime β ω) A) X +
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (-pairedShellTime β ω) A) X) := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm,
    bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : A i = 0
  · simp [hi, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  by_cases hj : A j = 0
  · simp [hj, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  rw [ckgSourceDampedWeight_eq_pairedShellCos β ω _ _ hω (hs i j hi hj)]
  have hp := pairedPhase_sum (ν j - ν i) (pairedShellTime β ω)
  push_cast at hp ⊢
  linear_combination -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC:ℂ) *
    (dllGaussianFilter β (ν i) * dllGaussianFilter β (ν j) / 2 : ℂ)/2 *
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A i) X) (parentFactor ρ (A j) X) * hp

/-- The original continuous damped CKG form equals a literal two-node DLL
parent whenever the active differences within each proposal have one shell. -/
theorem physicalCkgDampedEnergy_eq_pairedShell_nodes
    {D : ℕ} {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    (β ω : ℝ) (hω : 0 < ω) (A : P → Operator D)
    (hs : ∀ p i j, hermPhysicalBohrFamily H hH (A p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (A p) j ≠ 0 →
      let d := hermPhysicalBohrFrequencies H hH j - hermPhysicalBohrFrequencies H hH i
      d = 0 ∨ d = ω ∨ d = -ω) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun _ : Bool => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/2)
        (fun b : Bool => if b then pairedShellTime β ω else -pairedShellTime β ω) X := by
  unfold physicalCkgDampedEnergy physicalDllNodeEnergy
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, physicalDllTimePlainEnergy,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [ckgSourceDampedForm_eq_pairedShell β ω hω _ _ _ (hs p) X]
  rw [show (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ)/2 = ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re]
  ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian

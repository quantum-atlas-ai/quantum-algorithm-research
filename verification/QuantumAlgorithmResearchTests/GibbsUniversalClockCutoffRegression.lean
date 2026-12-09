import QuantumAlgorithmResearch.GibbsParentHamiltonian.UniversalClockCutoff
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! A true n-spin spectral consumer: the delta parameters below are not
supplied. They are the two actual smallest positive CKG eigenvalues.
The fitted norm of the complete plain DLL parent remains on the tail. -/
open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (R : ℝ) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤ Real.exp (Real.pi^2/4) *
      (clockCutoffRatio β R * physicalLocalPauliCkgPlainPositiveGap n H hH β +
       Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (Real.exp (-(Real.pi/β)*R) * (8/Real.pi)) *
         dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) := by
  have he : β*(Real.pi/β) = Real.pi := by field_simp
  have ht := clockSechTail_le_exponential (R := R) hβ (div_nonneg Real.pi_pos.le hβ.le)
    (show β*(Real.pi/β)<2*Real.pi by rw [he]; linarith [Real.pi_pos])
  rw [he, show 2*Real.pi-Real.pi=Real.pi by ring] at ht
  apply (physicalCkgGaps_le_clockCutoff hn H hH hβ R).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
      (show 0 ≤ dllClockTop H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) from norm_nonneg _)))
    (Real.exp_nonneg _)

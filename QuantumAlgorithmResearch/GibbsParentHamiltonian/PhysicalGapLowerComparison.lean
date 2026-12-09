module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-!
# Lower source comparison for the actual positive parent gaps

The original complete source spectra and their Gibbs kernels supply both
form gaps. A lower energy comparison therefore controls the damped minimum
positive eigenvalue from below. Nonpositive coefficients are included and
do not require division or a spurious positive-gap assumption.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem formGap_lower_mul_source {D : ℕ} {E0 Eg : Operator D → ℝ}
    {W : Operator D} {c r : ℝ} (hc : 0 ≤ c)
    (hcmp : ∀ X, c * E0 X ≤ Eg X) (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E0 W r) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast Eg W (c * r) := by
  intro X
  calc
    (c * r) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar W X = c * (r * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar W X) := by ring
    _ ≤ c * E0 X := mul_le_mul_of_nonneg_left (hgap X) hc
    _ ≤ Eg X := hcmp X

/-- Lower comparison between the genuine minimum positive DLL eigenvalues. -/
theorem physicalLocalPauliDllPositiveGap_lower_comparison_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (c : ℝ)
    (hcmp : ∀ X, c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    c * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β := by
  by_cases hc : 0 ≤ c
  · have hgap := formGap_lower_mul_source hc hcmp
      (physicalLocalPauliDllPlainPositiveGap_formGap_of_commuting hn H hH β hcomm)
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
      (physicalLocalPauliDllDamped_positiveSpectrum_nonempty_of_commuting hn H hH hβ hcomm)
      (c * physicalLocalPauliDllPlainPositiveGap n H hH β)
    intro i hi
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalDllDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hc))
      (physicalLocalPauliDllPlainPositiveGap_pos_of_commuting hn H hH β hcomm).le).trans
      (physicalLocalPauliDllDampedPositiveGap_pos_of_commuting hn H hH hβ hcomm).le

/-- The CKG lower transfer uses the complete physical spectrum and its proved Gibbs kernel. -/
theorem physicalLocalPauliCkgPositiveGap_lower_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (c : ℝ)
    (hcmp : ∀ X, c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    c * physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  by_cases hc : 0 ≤ c
  · have hgap := formGap_lower_mul_source hc hcmp
      (physicalLocalPauliCkgPlainPositiveGap_formGap hn H hH hβ)
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
      (physicalLocalPauliCkgDamped_positiveSpectrum_nonempty hn H hH hβ)
      (c * physicalLocalPauliCkgPlainPositiveGap n H hH β)
    intro i hi
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalCkgDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hc))
      (physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ).le).trans
      (physicalLocalPauliCkgDampedPositiveGap_pos hn H hH hβ).le

end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgPositiveGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-!
# Genuine minimum positive DLL gaps and their source comparison

The spectra below belong to the actual complete physical DLL parent matrices.
For the commuting-conjugate model their Gibbs kernels prove nontriviality;
positivity, attainment, and form gaps follow from the full spectral expansion.
Finite-model positivity does not assert a size-uniform absolute spectral gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem physicalLocalPauliDllPlainParentOp_ne_zero_of_commuting {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_commuting
    hn H hH β hcomm X).mp hX

theorem physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliDllPlainParentOp_ne_zero_of_commuting hn H hH β hcomm)

/-- The actual minimum positive spectrum; the inherited empty-spectrum value is zero. -/
noncomputable def physicalLocalPauliDllPlainPositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))

theorem physicalLocalPauliDllPlainPositiveGap_pos_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_commuting hn H hH β hcomm)

theorem physicalLocalPauliDllPlainPositiveGap_attained_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliDllPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_commuting hn H hH β hcomm)

theorem physicalLocalPauliDllPlainPositiveGap_formGap_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_commuting
      hn H hH β hcomm X).mp hX)
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact h X

theorem physicalLocalPauliDllDampedParentOp_ne_zero_of_commuting {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliDllDampedParentOp_eq_zero_iff_of_commuting
    hn H hH hβ hcomm X).mp hX

theorem physicalLocalPauliDllDamped_positiveSpectrum_nonempty_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliDllDampedParentOp_ne_zero_of_commuting hn H hH hβ hcomm)

/-- The actual minimum positive spectrum; the inherited empty-spectrum value is zero. -/
noncomputable def physicalLocalPauliDllDampedPositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))

theorem physicalLocalPauliDllDampedPositiveGap_pos_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    0 < physicalLocalPauliDllDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty_of_commuting hn H hH hβ hcomm)

theorem physicalLocalPauliDllDampedPositiveGap_attained_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliDllDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty_of_commuting hn H hH hβ hcomm)

theorem physicalLocalPauliDllDampedPositiveGap_formGap_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllDampedPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliDllDampedParentOp_eq_zero_iff_of_commuting
      hn H hH hβ hcomm X).mp hX)
  intro X
  rw [physicalDllDampedEnergy_eq_parentOp]
  exact h X

/-- The complete all-input source comparison controls the actual two minimum positive gaps.
The damped form-gap is derived internally from its complete physical spectrum. -/
theorem physicalLocalPauliDllPositiveGap_comparison_of_commuting
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β / c ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hgap := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc hcmp
    (physicalLocalPauliDllDampedPositiveGap_formGap_of_commuting hn H hH hβ hcomm)
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_commuting hn H hH β hcomm)
    (physicalLocalPauliDllDampedPositiveGap n H hH β / c)
  intro i hi
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllPlainEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

private theorem dll_sourcePositiveGap_eq_zero_of_map_zero {D : ℕ}
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hzero : L = 0) : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL = 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
  intro h
  obtain ⟨i, hi⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff L hL).mp h
  have hmat : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L = 0 := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff L).mpr hzero
  have heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL = 0 :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian L hL).eigenvalues_eq_zero_iff.mpr hmat
  have hi0 : (0 : ℝ) < 0 := by simpa only [heig, Pi.zero_apply] using hi
  exact (lt_irrefl 0) hi0

/-- The empty physical Pauli source has no positive spectrum. -/
theorem physicalLocalPauliDllPlainPositiveGap_zero_sites
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllPlainPositiveGap 0 H hH β = 0 := by
  apply dll_sourcePositiveGap_eq_zero_of_map_zero
  simp [physicalDllPlainParentOp]

theorem physicalLocalPauliDllDampedPositiveGap_zero_sites
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllDampedPositiveGap 0 H hH β = 0 := by
  apply dll_sourcePositiveGap_eq_zero_of_map_zero
  simp [physicalDllDampedParentOp]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

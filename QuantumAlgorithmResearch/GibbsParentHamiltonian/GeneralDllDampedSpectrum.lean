module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-!
# Positive spectrum of the general damped DLL parent, no commutativity

The unrestricted damped kernel of `GeneralDllDampedKernel` identifies the
kernel of the complete physical damped DLL parent with the Gibbs square-root
line for every `n > 0`, `β > 0`, and every finite Hermitian Hamiltonian,
without any commuting hypothesis. Connecting that kernel to the *existing*
actual gap object `physicalLocalPauliDllDampedPositiveGap` of
`PhysicalDllGap` gives, for the same original normalized `3n` local-Pauli
proposals and the same Gibbs state: a nonzero parent, a nonempty positive
spectrum, a strictly positive attained minimum, the complete `FormGapAtLeast`
coercivity, an eigenvalue-level form-gap bound, and an actual HS-unit
Gibbs-orthogonal eigenoperator attaining the gap. This is finite-system
positivity only; no size-uniform absolute gap and no cross-family constant
are claimed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Every actual eigenoperator of a self-adjoint source map has HS norm one:
the reshaped Mathlib eigenvector basis is orthonormal. -/
theorem sourceEigenoperator_hsInner_self (L : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (i : Fin D × Fin D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) = 1 := by
  have h1 := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector_inner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i)
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector_eigenoperator L hL i] at h1
  have hnorm := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian L hL).eigenvectorBasis.orthonormal.1 i
  rw [← h1, inner_self_eq_norm_sq_to_K, hnorm]
  norm_num

section CompleteLocalPauliFamily

/-- The complete physical damped DLL parent is nonzero for every `n > 0` and
`β > 0`, with no commutativity hypothesis, via the unrestricted kernel. -/
theorem physicalLocalPauliDllDampedParentOp_ne_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliDllDampedParentOp_eq_zero_iff hn H hH hβ X).mp hX

/-- The actual positive spectrum of the complete physical damped DLL parent is
nonempty, with no commutativity hypothesis. -/
theorem physicalLocalPauliDllDamped_positiveSpectrum_nonempty {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliDllDampedParentOp_ne_zero hn H hH hβ)

/-- The *existing* actual gap `physicalLocalPauliDllDampedPositiveGap` is
strictly positive for every `n > 0`, `β > 0`, and every finite Hermitian
Hamiltonian, with no commutativity hypothesis. -/
theorem physicalLocalPauliDllDampedPositiveGap_pos {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ)

/-- The existing actual damped gap is attained by a genuine strictly positive
eigenvalue, with no commutativity hypothesis. -/
theorem physicalLocalPauliDllDampedPositiveGap_attained {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliDllDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ)

/-- The unrestricted kernel gives the complete `FormGapAtLeast` coercivity of
the physical damped DLL energy at the level of the existing actual gap, with no
commutativity hypothesis. -/
theorem physicalLocalPauliDllDampedPositiveGap_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllDampedPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliDllDampedParentOp_eq_zero_iff hn H hH hβ X).mp hX)
  intro X
  rw [physicalDllDampedEnergy_eq_parentOp]
  exact h X

/-- An arbitrary damped form-gap bound controls every actual positive
eigenvalue of the complete physical damped DLL parent. -/
theorem physicalLocalPauliDllDamped_eigenvalues_ge_formGap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i) :
    r ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    r _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)

/-- Any damped form-gap bound lifts to the existing actual minimum positive
spectrum, with no commutativity hypothesis. -/
theorem physicalLocalPauliDllDampedPositiveGap_ge_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliDllDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ) r
    (physicalLocalPauliDllDamped_eigenvalues_ge_formGap H hH β r hgap)

/-- **Attaining eigenoperator.** For every `n > 0`, `β > 0`, and every finite
Hermitian Hamiltonian, with no commutativity hypothesis, the existing actual
damped gap is attained by an actual eigenoperator of the complete physical
damped DLL parent that has HS norm one and is HS-orthogonal to the Gibbs
square root. -/
theorem physicalLocalPauliDllDamped_gap_hsUnit_eigenoperator {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliDllDampedPositiveGap n H hH β : ℂ) • X := by
  obtain ⟨i, hi, heq⟩ :=
    physicalLocalPauliDllDampedPositiveGap_attained hn H hH hβ
  refine ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i,
    sourceEigenoperator_hsInner_self _ _ i, ?_, ?_⟩
  · exact Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (by exact_mod_cast ne_of_gt hi :
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
          (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i : ℂ) ≠ 0)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  · rw [← heq]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

end CompleteLocalPauliFamily

end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ParentSuperoperator
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap

@[expose] public section

/-!
# Actual CKG eigenvalues consume source-form gap bounds

The complete D²-by-D² parent matrix retains every physical source mode.
Its nonzero eigenvectors are orthogonal to the actual Gibbs square root.
An already supplied `FormGapAtLeast` bound therefore bounds each actual
positive eigenvalue, including Mathlib's full Hermitian eigenvalue list.
The final comparison consumer is explicitly conditional: this module does
not produce a uniform comparison constant or a uniform positive gap.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Every nonzero actual plain-parent eigenoperator is HS orthogonal to the same Gibbs root. -/
theorem physicalCkgPlainParent_eigenvector_orthogonal {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (X : Operator D) {lam : ℂ} (hlam : lam ≠ 0)
    (heig : physicalCkgPlainParentOp H hH β A X = lam • X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _ (physicalCkgPlainParentOp_selfAdjoint H hH β A)
    _ X (physicalCkgPlainParentOp_gibbsRoot H hH β A) hlam heig

/-- The damped factor-two normalization is inherited from the existing actual map. -/
theorem physicalCkgDampedParent_eigenvector_orthogonal {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (X : Operator D) {lam : ℂ} (hlam : lam ≠ 0)
    (heig : physicalCkgDampedParentOp H hH β A X = lam • X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _ (physicalCkgDampedParentOp_selfAdjoint H hH β A)
    _ X (physicalCkgDampedParentOp_gibbsRoot H hH β A) hlam heig

/-- A plain source-form gap bounds each positive eigenvalue of the actual complete matrix. -/
theorem physicalLocalPauliCkgPlain_matrix_eigenvalue_ge_formGap
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r lam : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (hlam : 0 < lam) (x : (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) → ℂ)
    (hx : x ≠ 0)
    (heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) *ᵥ x =
      (lam : ℂ) • x) : r ≤ lam :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgPlainEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    r lam hgap (ne_of_gt hlam) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_ne_zero hx)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_eigenvector _ x (lam : ℂ) heig)

/-- The same bound consumes the actual complete damped matrix and its exact source energy. -/
theorem physicalLocalPauliCkgDamped_matrix_eigenvalue_ge_formGap
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r lam : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (hlam : 0 < lam) (x : (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) → ℂ)
    (hx : x ≠ 0)
    (heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) *ᵥ x =
      (lam : ℂ) • x) : r ≤ lam :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    r lam hgap (ne_of_gt hlam) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_ne_zero hx)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_eigenvector _ x (lam : ℂ) heig)

/-- The statement applies directly to Mathlib's actual plain-parent Hermitian spectrum. -/
theorem physicalLocalPauliCkgPlain_eigenvalues_ge_formGap
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i) :
    r ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgPlainEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    r _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

/-- The full damped spectrum uses the same physical Gibbs direction and normalization. -/
theorem physicalLocalPauliCkgDamped_eigenvalues_ge_formGap
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i) :
    r ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    r _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

/--
An explicitly supplied complete source comparison transfers a damped form gap
to every actual positive plain-parent eigenvalue. Neither hypothesis is produced here.
-/
theorem physicalLocalPauliCkgPlain_eigenvalues_ge_transferred_formGap
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β c r : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i) :
    r / c ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i :=
  physicalLocalPauliCkgPlain_eigenvalues_ge_formGap n H hH β (r / c)
    (Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc hcmp hgap) i hi

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Independent literal consumers of the complete physical parent spectrum. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

-- The source-form premise is expanded into its actual HS variance, and the
-- conclusion concerns a mulVec eigenvalue of the complete normalized Pauli parent.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r lam : ℝ)
    (hgap : ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      r * ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re -
        Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X) /
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (CFC.sqrt (hermGibbs H hH β))).re) ≤
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hlam : 0 < lam)
    (x : (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) → ℂ)
    (hx : x ≠ 0)
    (heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) *ᵥ x =
      (lam : ℂ) • x) : r ≤ lam :=
  physicalLocalPauliCkgPlain_matrix_eigenvalue_ge_formGap n H hH β r lam hgap hlam x hx heig

-- This directly spells Mathlib's actual full-matrix eigenvalue, rather than
-- a freely supplied surrogate matrix or an independently defined gap.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).eigenvalues i) :
    r ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).eigenvalues i :=
  physicalLocalPauliCkgDamped_eigenvalues_ge_formGap n H hH β r hgap i hi

-- No kernel or orthogonality hypothesis is supplied: the same Gibbs direction
-- follows from the actual damped parent's proved self-adjointness and zero action.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β lam : ℝ) (hlam : lam ≠ 0)
    (x : (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) → ℂ)
    (heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) *ᵥ x =
      (lam : ℂ) • x) :
    star (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector (CFC.sqrt (hermGibbs H hH β))) ⬝ᵥ x = 0 := by
  have horth := physicalCkgDampedParent_eigenvector_orthogonal H hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x)
    (by exact_mod_cast hlam : (lam : ℂ) ≠ 0)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector_eigenvector _ x (lam : ℂ) heig)
  have hv := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_hsInner (CFC.sqrt (hermGibbs H hH β)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceUnvector x)
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_unvector] at hv
  rw [hv]
  exact horth

-- The comparison and damped form gap are explicit premises. The implementation
-- only transports them to every positive eigenvalue of the actual plain matrix.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β c r : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).eigenvalues i) :
    r / c ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).eigenvalues i :=
  physicalLocalPauliCkgPlain_eigenvalues_ge_transferred_formGap n H hH β c r
    hc hcmp hgap i hi

-- The full plain matrix is expanded in all D² matrix units and the complete
-- original 3n normalized family; Hermiticity and PSD are proved together.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    let M : Matrix (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) ℂ :=
      fun a b =>
        (∑ p : Fin n × Fin 3, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
          (fun u v : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) =>
            Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH u)
              (hermPhysicalBohrFrequencies H hH v))
          (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)))
          (matUnit b.1 b.2 1) a.1 a.2
    M.IsHermitian ∧ M.PosSemidef := by
  change (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).IsHermitian ∧
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).PosSemidef
  exact ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian _
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)),
    physicalCkgPlainParentMatrix_posSemidef H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)⟩

-- The damped literal Gram is doubled: Frozen family Gram already contains 1/2.
-- The complete phase kernel and all original physical proposals remain visible.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    let M : Matrix (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) ℂ :=
      fun a b =>
        (∑ p : Fin n × Fin 3, (2 : ℂ) • Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
          (fun u v : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) =>
            Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH u)
              (hermPhysicalBohrFrequencies H hH v) *
            Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH u -
              hermPhysicalBohrFrequencies H hH v))
          (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)))
          (matUnit b.1 b.2 1) a.1 a.2
    M.IsHermitian ∧ M.PosSemidef := by
  change (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).IsHermitian ∧
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).PosSemidef
  exact ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian _
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)),
    physicalCkgDampedParentMatrix_posSemidef H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)⟩

#print axioms physicalCkgPlainParentMatrix_posSemidef
#print axioms physicalCkgDampedParentMatrix_posSemidef
#print axioms physicalLocalPauliCkgPlain_eigenvalues_ge_formGap
#print axioms physicalLocalPauliCkgDamped_eigenvalues_ge_formGap
#print axioms physicalLocalPauliCkgPlain_eigenvalues_ge_transferred_formGap

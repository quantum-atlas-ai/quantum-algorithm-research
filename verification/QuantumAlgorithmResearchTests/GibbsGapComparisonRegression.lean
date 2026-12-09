import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Literal full-spectrum, Gibbs-kernel and actual minimum-gap comparison consumers. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

example {D : ℕ} (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re = ∑ i : Fin D × Fin D,
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i * Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) X) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_energy_eq_sum_eigenvalues L hL X

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ X
  simpa [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, hX] using h

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalLocalPauliCkgDampedPositiveGap n H hH β *
        ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re - Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X) /
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (CFC.sqrt (hermGibbs H hH β))).re) ≤
        physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) / c ≤
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) :=
  physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ c hc hcmp

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (2 / 3 : ℝ) * physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ (3 / 2) (by norm_num) hcmp
  convert h using 1
  ring

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n), X ≠ 0 ∧
      physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliCkgPlainPositiveGap n H hH β : ℂ) • X ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 := by
  obtain ⟨i, hi, heq⟩ := physicalLocalPauliCkgPlainPositiveGap_attained hn H hH hβ
  let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have heig := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i
  rw [heq] at heig
  refine ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i, heig, ?_⟩
  exact physicalCkgPlainParent_eigenvector_orthogonal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) _
    (by exact_mod_cast ne_of_gt (physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ)) heig

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliCkgDampedPositiveGap 0 H hH β = 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
  intro h
  obtain ⟨i, hi⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff _ _).mp h
  have hz : physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) = 0 := by
    simp [physicalCkgDampedParentOp]
  have he : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0)) = 0 :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))).eigenvalues_eq_zero_iff.mpr
      ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff _).mpr hz)
  have he' := congrFun he i
  simp only [Pi.zero_apply] at he'
  rw [he'] at hi
  exact (lt_irrefl 0) hi

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_energy_eq_sum_eigenvalues
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_coercive_on_kernel_orthogonal
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
#print axioms physicalLocalPauliCkgDampedPositiveGap_formGap
#print axioms physicalLocalPauliCkgPositiveGap_comparison

import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgPositiveGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Literal consumers of the full, attained minimum positive CKG spectrum. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

example {D : ℕ} (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) :
    0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL ↔
      ∃ i : Fin D × Fin D, 0 < (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian L hL).eigenvalues i :=
  (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos_iff L hL).trans (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff L hL)

example (L : Operator 0 →ₗ[ℂ] Operator 0) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL = 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
  intro h
  obtain ⟨i, _⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff L hL).mp h
  exact Fin.elim0 i.1

example {D : ℕ} (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hE : ∀ X, 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re) (hL0 : L ≠ 0) :
    ∃ i : Fin D × Fin D, 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i = Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained L hL
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero L hL hE hL0)

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 :=
  physicalLocalPauliCkgPlainParentOp_ne_zero hn H hH hβ

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliCkgDampedPositiveGap_pos hn H hH hβ

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliCkgPlainPositiveGap n H hH β ∧
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i := by
  obtain ⟨i, hi, heq⟩ := physicalLocalPauliCkgPlainPositiveGap_attained hn H hH hβ
  exact ⟨i, heq, hi⟩

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliCkgDampedPositiveGap_ge_formGap hn H hH hβ r hgap

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (c r : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r / c ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_ge_transferred_formGap hn H hH hβ c r hc hcmp hgap

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliCkgPlainPositiveGap 0 H hH β = 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
  intro h
  obtain ⟨i, hi⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff _ _).mp h
  have hz : physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) = 0 := by
    simp [physicalCkgPlainParentOp]
  have he : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0)) = 0 :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0))).eigenvalues_eq_zero_iff.mpr
      ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff _).mpr hz)
  have he' := congrFun he i
  simp only [Pi.zero_apply] at he'
  rw [he'] at hi
  exact (lt_irrefl 0) hi

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero
#print axioms physicalLocalPauliCkgPlainPositiveGap_pos
#print axioms physicalLocalPauliCkgDampedPositiveGap_pos
#print axioms physicalLocalPauliCkgPlainPositiveGap_ge_transferred_formGap

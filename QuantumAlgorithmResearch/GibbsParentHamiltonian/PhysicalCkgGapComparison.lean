module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgPositiveGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# Full source domination transfers the actual minimum positive CKG gap

The actual minimum positive damped spectrum now supplies its own form-gap
premise, by complete spectral expansion and the already proved Gibbs kernel.
The last theorem therefore requires only the original all-input source
comparison (and its positive constant), not an additional guessed gap bound.
Producing a size-uniform model comparison remains a separate open obligation.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem physicalLocalPauliCkgPlainPositiveGap_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgPlainPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ X).mp hX)
  intro X
  rw [physicalCkgPlainEnergy_eq_parentOp]
  exact h X

theorem physicalLocalPauliCkgDampedPositiveGap_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgDampedPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ X).mp hX)
  intro X
  rw [physicalCkgDampedEnergy_eq_parentOp]
  exact h X

/-- Actual minimum-gap comparison for the original complete normalized Pauli CKG parents. -/
theorem physicalLocalPauliCkgPositiveGap_comparison {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (c : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β / c ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_ge_transferred_formGap hn H hH hβ c
    (physicalLocalPauliCkgDampedPositiveGap n H hH β) hc hcmp
    (physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

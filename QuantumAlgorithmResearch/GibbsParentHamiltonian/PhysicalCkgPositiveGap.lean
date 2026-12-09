module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgSpectralGap

@[expose] public section

/-!
# Genuine positive gaps of the original complete CKG parents

For n > 0 and beta > 0 the existing exact kernel theorem, together with
two independent matrix units, proves that each actual parent is nonzero.
Consequently the full positive spectrum is nonempty and its minimum is
attained and strictly positive.  This is finite-system positivity only.
The quantitative comparison consumer still requires the complete source
comparison and a damped form-gap bound; neither is manufactured here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem one_lt_localPauliDimension {n : ℕ} (hn : 0 < n) :
    1 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_eq_two_pow, pow_succ]
    have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega

theorem physicalLocalPauliCkgPlainParentOp_ne_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ X).mp hX

theorem physicalLocalPauliCkgDampedParentOp_ne_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ X).mp hX

theorem physicalLocalPauliCkgPlain_positiveSpectrum_nonempty {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliCkgPlainParentOp_ne_zero hn H hH hβ)

theorem physicalLocalPauliCkgDamped_positiveSpectrum_nonempty {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliCkgDampedParentOp_ne_zero hn H hH hβ)

noncomputable def physicalLocalPauliCkgPlainPositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))

noncomputable def physicalLocalPauliCkgDampedPositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))

theorem physicalLocalPauliCkgPlainPositiveGap_pos {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) : 0 < physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (physicalLocalPauliCkgPlain_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliCkgDampedPositiveGap_pos {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) : 0 < physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (physicalLocalPauliCkgDamped_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliCkgPlainPositiveGap_attained {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliCkgPlain_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliCkgDampedPositiveGap_attained {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliCkgDamped_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliCkgPlainPositiveGap_ge_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _ (physicalLocalPauliCkgPlain_positiveSpectrum_nonempty hn H hH hβ)
    r (physicalLocalPauliCkgPlain_eigenvalues_ge_formGap n H hH β r hgap)

theorem physicalLocalPauliCkgDampedPositiveGap_ge_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _ (physicalLocalPauliCkgDamped_positiveSpectrum_nonempty hn H hH hβ)
    r (physicalLocalPauliCkgDamped_eigenvalues_ge_formGap n H hH β r hgap)

/-- The original full source comparison bounds the actual minimum positive plain spectrum. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_transferred_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (c r : ℝ) (hc : 0 < c)
    (hcmp : ∀ X, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) r) :
    r / c ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β :=
  physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ (r / c)
    (Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc hcmp hgap)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

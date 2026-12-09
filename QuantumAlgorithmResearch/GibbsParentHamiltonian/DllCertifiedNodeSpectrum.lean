import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthComparison
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# The actual DLL spectrum of a certified finite quadrature rule

A finite set of real times and nonnegative weights defines a DLL parent with
the existing Gaussian filter and full local-Pauli proposals. If its energy
approximates the damped DLL energy on **every** complex input with relative
error less than one, it has exactly the Gibbs square-root kernel and a
nonempty positive spectrum. Its attained minimum positive eigenvalue is
between `1 - η` and `1 + η` times the actual damped gap. No temperature
window, frequency left inverse, mass normalization or external form-gap
assumption is needed. The quadrature error itself is an input.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The actual minimum positive eigenvalue of this DLL node parent. The
positivity and attainment results below rule out an empty positive spectrum. -/
noncomputable def physicalLocalPauliDllNodePositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (weights times : ι → ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap
    (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)

/-- A strictly positive relative lower factor preserves exactly the damped Gibbs kernel. -/
theorem physicalLocalPauliDllNodeEnergy_eq_zero_iff_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hz
    apply (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X).mp
    have hl := (energy_two_sided_of_abs_sub (herr X)).1
    rw [hz] at hl
    apply le_antisymm _ (physicalDllDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    by_contra! hpos
    exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr hη) hpos)
  · rintro ⟨c, rfl⟩
    rw [physicalDllNodeEnergy_eq_parentOp, map_smul, physicalDllNodeParentOp_gibbsRoot,
      smul_zero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- The zero eigenoperators of the actual finite-node DLL parent. -/
theorem physicalLocalPauliDllNodeParentOp_eq_zero_iff_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hz
    apply (physicalLocalPauliDllNodeEnergy_eq_zero_iff_of_relativeError
      hn H hH hβ weights times hη herr X).mp
    rw [physicalDllNodeEnergy_eq_parentOp, hz]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    rw [map_smul, physicalDllNodeParentOp_gibbsRoot, smul_zero]

/-- The complete DLL node kernel as a submodule. -/
theorem physicalLocalPauliDllNodeParentOp_ker_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    LinearMap.ker (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker, physicalLocalPauliDllNodeParentOp_eq_zero_iff_of_relativeError
    hn H hH hβ weights times hη herr X, Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

/-- For a nontrivial qubit system the positive node spectrum is nonempty. -/
theorem physicalLocalPauliDllNode_positiveSpectrum_nonempty_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum
      (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times)).Nonempty := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalDllNodeParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw)
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliDllNodeParentOp_eq_zero_iff_of_relativeError
    hn H hH hβ weights times hη herr X).mp hX

/-- The actual finite-node minimum is positive. -/
theorem physicalLocalPauliDllNodePositiveGap_pos_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    0 < physicalLocalPauliDllNodePositiveGap n H hH β weights times :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllNode_positiveSpectrum_nonempty_of_relativeError
      hn H hH hβ weights times hw hη herr)

/-- The minimum is attained by an actual positive node-parent eigenvalue. -/
theorem physicalLocalPauliDllNodePositiveGap_attained_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) i =
      physicalLocalPauliDllNodePositiveGap n H hH β weights times :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllNode_positiveSpectrum_nonempty_of_relativeError
      hn H hH hβ weights times hw hη herr)

/-- The actual minimum positive eigenoperator has unit HS norm and is Gibbs-orthogonal. -/
theorem physicalLocalPauliDllNode_gap_hsUnit_eigenoperator_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X =
        (physicalLocalPauliDllNodePositiveGap n H hH β weights times : ℂ) • X := by
  obtain ⟨i, hi, heq⟩ := physicalLocalPauliDllNodePositiveGap_attained_of_relativeError
    hn H hH hβ weights times hw hη herr
  refine ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) i,
    sourceEigenoperator_hsInner_self _ _ i, ?_, ?_⟩
  · exact Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _
      (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      _ _ (physicalDllNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (by exact_mod_cast ne_of_gt hi :
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
          (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) i : ℂ) ≠ 0)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  · rw [← heq]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

/-- The certified node gap supplies its own form-gap on the Gibbs line complement. -/
theorem physicalLocalPauliDllNodePositiveGap_formGap_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliDllNodePositiveGap n H hH β weights times) := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalDllNodeParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw)
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (fun X hX => (physicalLocalPauliDllNodeParentOp_eq_zero_iff_of_relativeError
      hn H hH hβ weights times hη herr X).mp hX)
  intro X
  rw [physicalDllNodeEnergy_eq_parentOp]
  exact h X

/-- Two-sided comparison of the actual node and damped gaps from the relative energy error. -/
theorem physicalLocalPauliDllNodePositiveGap_compare_damped_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (1 - η) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
        physicalLocalPauliDllNodePositiveGap n H hH β weights times ∧
      physicalLocalPauliDllNodePositiveGap n H hH β weights times ≤
        (1 + η) * physicalLocalPauliDllDampedPositiveGap n H hH β := by
  have htwo := fun X => energy_two_sided_of_abs_sub (herr X)
  have hg := physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ
  have hnform := physicalLocalPauliDllNodePositiveGap_formGap_of_relativeError
    hn H hH hβ weights times hw hη herr
  constructor
  · have hlo : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
        (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (CFC.sqrt (hermGibbs H hH β))
        ((1 - η) * physicalLocalPauliDllDampedPositiveGap n H hH β) := by
      intro X
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hg X) (sub_nonneg.mpr hη.le)).trans (htwo X).1
    obtain ⟨i, hi, heq⟩ := physicalLocalPauliDllNodePositiveGap_attained_of_relativeError
      hn H hH hβ weights times hw hη herr
    rw [← heq]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
      (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      _ (physicalDllNodeEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      _ (physicalDllNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      _ _ hlo (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  · have hc : 0 < 1 + η := by linarith only [hη0]
    have hu := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc (fun X => (htwo X).2) hnform
    have h := physicalLocalPauliDllDampedPositiveGap_ge_formGap hn H hH hβ
      (physicalLocalPauliDllNodePositiveGap n H hH β weights times / (1 + η)) hu
    exact ((div_le_iff₀ hc).mp h).trans_eq (mul_comm _ _)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

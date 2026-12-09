import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Actual parent and positive spectrum of the explicit finite DLL grid

`physicalDllNodeParentOp` is the real-weighted sum of `parentGramFamOp`
whose coefficient is the rank-one product of `dllGaussianFilter`. Its
Hilbert–Schmidt Rayleigh form is the existing `physicalDllNodeEnergy`;
the original half mass stays inside `parentGramFamOp`. Self-adjoint sums
reuse the CKG node helpers. Repeated Bohr components stay in the full Gram.

The kernel, nonzero parent, actual `sourcePositiveGap`, `FormGapAtLeast`
coercivity, and HS-unit Gibbs-orthogonal eigenoperator are proved only for
the existing uniform physical grid of `FiniteTimeDllKernel`. That grid
already builds its frequency left inverse internally. These endpoints take
no external `hR`, commutation, kernel, or gap hypothesis. The t = 0 plain
DLL parent is not given a kernel here, and no size-uniform absolute gap is
claimed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]

noncomputable def physicalDllNodeParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    Operator D →ₗ[ℂ] Operator D :=
  ∑ i, ((weights i : ℝ) : ℂ) • ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D =>
      dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
        dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p)))

theorem physicalDllNodeEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) (X : Operator D) :
    physicalDllNodeEnergy H hH β A weights times X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllNodeParentOp H hH β A weights times X)).re := by
  unfold physicalDllNodeEnergy physicalDllNodeParentOp physicalDllTimePlainEnergy
  rw [LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b : Fin D × Fin D =>
      dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
        dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p))) X

theorem physicalDllNodeParentOp_selfAdjoint (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllNodeParentOp H hH β A weights times) := by
  apply sourceSelfAdjoint_sum
  intro i
  apply sourceSelfAdjoint_smul_real
  apply sourceSelfAdjoint_sum
  intro p
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b : Fin D × Fin D =>
      dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
        dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
    (fun _ _ => mul_comm _ _)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p)))

theorem physicalDllNodeParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllNodeParentOp H hH β A weights times X)).re := by
  rw [← physicalDllNodeEnergy_eq_parentOp]
  exact physicalDllNodeEnergy_nonneg H hH β A weights times hw X

theorem physicalDllNodeParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    physicalDllNodeParentOp H hH β A weights times (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalDllNodeParentOp
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  have hz : ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
      (fun a b : Fin D × Fin D =>
        dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
          dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
      (hermGibbs H hH β)
      (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
        (hermPhysicalBohrFamily H hH (A p))) (CFC.sqrt (hermGibbs H hH β)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [parentFactor_sqrt (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), map_zero, smul_zero]
  rw [hz, smul_zero]

/-- The existing uniform full-frequency grid, as a parent operator. -/
noncomputable def physicalDllUniformGridParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) : Operator D →ₗ[ℂ] Operator D :=
  physicalDllNodeParentOp H hH β A
    (fun _ : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))) =>
      1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ))
    (fun i => (i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH))

theorem physicalDllUniformGridEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalDllUniformGridEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllUniformGridParentOp H hH β A X)).re := by
  unfold physicalDllUniformGridEnergy physicalDllUniformGridParentOp
  exact physicalDllNodeEnergy_eq_parentOp H hH β A _ _ X

theorem physicalDllUniformGridParentOp_selfAdjoint (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllUniformGridParentOp H hH β A) := by
  unfold physicalDllUniformGridParentOp
  exact physicalDllNodeParentOp_selfAdjoint H hH β A _ _

theorem physicalDllUniformGridParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllUniformGridParentOp H hH β A X)).re := by
  rw [physicalDllUniformGridParentOp, ← physicalDllNodeEnergy_eq_parentOp]
  exact physicalDllNodeEnergy_nonneg H hH β A _ _
    (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) X

theorem physicalDllUniformGridParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) :
    physicalDllUniformGridParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [physicalDllUniformGridParentOp]
  exact physicalDllNodeParentOp_gibbsRoot H hH β A _ _

section CompleteLocalPauliFamily

theorem physicalLocalPauliDllUniformGridParentOp_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ X).mp
    rw [physicalDllUniformGridEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    rw [map_smul, physicalDllUniformGridParentOp_gibbsRoot, smul_zero]

theorem physicalLocalPauliDllUniformGridParentOp_ker {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliDllUniformGridParentOp_eq_zero_iff hn H hH hβ X,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

theorem physicalLocalPauliDllUniformGridParentOp_ne_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliDllUniformGridParentOp_eq_zero_iff hn H hH hβ X).mp hX

theorem physicalLocalPauliDllUniformGrid_positiveSpectrum_nonempty {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllUniformGridParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalLocalPauliDllUniformGridParentOp_ne_zero hn H hH hβ)

noncomputable def physicalLocalPauliDllUniformGridPositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))

theorem physicalLocalPauliDllUniformGridPositiveGap_pos {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllUniformGridPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllUniformGrid_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliDllUniformGridPositiveGap_attained {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
        physicalLocalPauliDllUniformGridPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllUniformGrid_positiveSpectrum_nonempty hn H hH hβ)

theorem physicalLocalPauliDllUniformGridPositiveGap_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliDllUniformGridPositiveGap n H hH β) := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllUniformGridParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllUniformGridParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX =>
      (physicalLocalPauliDllUniformGridParentOp_eq_zero_iff hn H hH hβ X).mp hX)
  intro X
  rw [physicalDllUniformGridEnergy_eq_parentOp]
  exact h X

theorem physicalLocalPauliDllUniformGrid_gap_hsUnit_eigenoperator {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliDllUniformGridPositiveGap n H hH β : ℂ) • X := by
  obtain ⟨i, hi, heq⟩ :=
    physicalLocalPauliDllUniformGridPositiveGap_attained hn H hH hβ
  refine ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i,
    sourceEigenoperator_hsInner_self _ _ i, ?_, ?_⟩
  · exact Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _
      (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ (physicalDllUniformGridParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (by exact_mod_cast ne_of_gt hi :
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
          (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i : ℂ) ≠ 0)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  · rw [← heq]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

end CompleteLocalPauliFamily

end QuantumAlgorithmResearch.GibbsParentHamiltonian

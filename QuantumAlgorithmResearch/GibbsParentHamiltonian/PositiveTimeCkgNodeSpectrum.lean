module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodes
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
public import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-!
# The actual parent operator and positive spectrum of finite CKG time nodes

The finite positive time-node source of `PositiveTimeCkgNodes` is upgraded
from its exact energy and proved form lower bound to its actual full parent linear map: the real
probability-weighted finite sum of the pinned Frozen `parentGramFamOp` for
every phase/time node, every original proposal, and every ordered spectral
component with the original source weights. No black-box positive
semidefinite operator is assumed; positivity, self-adjointness, the exact
Gibbs kernel line, and the actual minimum positive eigenvalue are proved
from the same definitions. For probability weights the actual node gap
dominates the original plain minimum positive gap. This module proves the
lower bound and the kernel only; the quadrature upper error and the general
D08 comparison are separate obligations, not asserted here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]

/-! ### Self-adjointness closure under real weighted finite sums -/

theorem sourceSelfAdjoint_sum {κ : Type*} [Fintype κ]
    {L : κ → Operator D →ₗ[ℂ] Operator D}
    (hL : ∀ k, Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (L k)) : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (∑ k, L k) := by
  intro X Y
  simp only [LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right]
  exact Finset.sum_congr rfl fun k _ => hL k X Y

theorem sourceSelfAdjoint_smul_real (c : ℝ) {L : Operator D →ₗ[ℂ] Operator D}
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (((c : ℝ) : ℂ) • L) := by
  intro X Y
  simp only [LinearMap.smul_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  rw [hL X Y]
  simp

/-! ### The actual node parent operator -/

/-- The complete phased finite-node parent: the real-weighted finite sum of
the actual `parentGramFamOp` of every phase/time node and original proposal,
with the original plain source weights and full repeated-frequency cross
terms. -/
noncomputable def physicalCkgNodeParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    Operator D →ₗ[ℂ] Operator D :=
  ∑ i, ((weights i : ℝ) : ℂ) • ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
      (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p)))

/-- The actual node energy is exactly the quadratic form of the node parent. -/
theorem physicalCkgNodeEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) (X : Operator D) :
    physicalCkgNodeEnergy H hH β A weights times X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgNodeParentOp H hH β A weights times X)).re := by
  unfold physicalCkgNodeEnergy physicalCkgNodeParentOp physicalCkgTimePlainEnergy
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
    (fun a b : Fin D × Fin D => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
      (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p))) X

theorem physicalCkgNodeParentOp_selfAdjoint (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalCkgNodeParentOp H hH β A weights times) := by
  apply sourceSelfAdjoint_sum
  intro i
  apply sourceSelfAdjoint_smul_real
  apply sourceSelfAdjoint_sum
  intro p
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b : Fin D × Fin D => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
      (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β _ _)
    (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
      (hermPhysicalBohrFamily H hH (A p)))

/-- The full node parent energy is nonnegative; it is the actual node energy. -/
theorem physicalCkgNodeParentOp_nonneg [NeZero D] (H : Operator D)
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (A : P → Operator D)
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgNodeParentOp H hH β A weights times X)).re := by
  rw [← physicalCkgNodeEnergy_eq_parentOp]
  exact physicalCkgNodeEnergy_nonneg H hH hβ A weights times hw X

/-- Frustration-freeness of the actual node parent operator. -/
theorem physicalCkgNodeParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) :
    physicalCkgNodeParentOp H hH β A weights times (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalCkgNodeParentOp
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  have hz : ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
      (fun a b : Fin D × Fin D => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
        (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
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

theorem physicalCkgNodeParentOp_smul_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (weights times : ι → ℝ) (c : ℂ) :
    physicalCkgNodeParentOp H hH β A weights times
      (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalCkgNodeParentOp_gibbsRoot H hH β A weights times, smul_zero]

/-- Exact kernel of the complete actual node parent operator for any nonzero
nonnegative finite node rule; no zero-node, commutation, or high-temperature
assumption. -/
theorem physicalLocalPauliCkgNodeParentOp_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliCkgNodeEnergy_eq_zero_iff hn H hH hβ weights times hw hpos X).mp
    rw [physicalCkgNodeEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalCkgNodeParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      weights times c

/-- The linear-map kernel is exactly the complex Gibbs square-root span. -/
theorem physicalLocalPauliCkgNodeParentOp_ker {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    LinearMap.ker (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliCkgNodeParentOp_eq_zero_iff hn H hH hβ weights times hw hpos X,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

/-! ### The actual node positive spectrum -/

theorem physicalLocalPauliCkgNodeParentOp_ne_zero {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times ≠ 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
    (CFC.sqrt (hermGibbs H hH β))
  intro X hX
  exact (physicalLocalPauliCkgNodeParentOp_eq_zero_iff hn H hH hβ weights times hw hpos X).mp hX

theorem physicalLocalPauliCkgNode_positiveSpectrum_nonempty {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum
      (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times)).Nonempty := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw)
    (physicalLocalPauliCkgNodeParentOp_ne_zero hn H hH hβ weights times hw hpos)

/-- The actual minimum positive eigenvalue of the complete node parent. -/
noncomputable def physicalLocalPauliCkgNodePositiveGap (n : ℕ)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (weights times : ι → ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap
    (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)

theorem physicalLocalPauliCkgNodePositiveGap_pos {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    0 < physicalLocalPauliCkgNodePositiveGap n H hH β weights times :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliCkgNode_positiveSpectrum_nonempty hn H hH hβ weights times hw hpos)

theorem physicalLocalPauliCkgNodePositiveGap_attained {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          weights times) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          weights times) i =
        physicalLocalPauliCkgNodePositiveGap n H hH β weights times :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliCkgNode_positiveSpectrum_nonempty hn H hH hβ weights times hw hpos)

/-- The actual node positive gap supplies its own full form-gap predicate. -/
theorem physicalLocalPauliCkgNodePositiveGap_formGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliCkgNodePositiveGap n H hH β weights times) := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw)
    (CFC.sqrt (hermGibbs H hH β))
    (physicalCkgNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (fun X hX => (physicalLocalPauliCkgNodeParentOp_eq_zero_iff hn H hH hβ
      weights times hw hpos X).mp hX)
  intro X
  rw [physicalCkgNodeEnergy_eq_parentOp]
  exact h X

/-- A node source-form gap bounds each actual positive eigenvalue of the
complete node parent matrix. -/
theorem physicalLocalPauliCkgNode_eigenvalues_ge_formGap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ}
    (weights times : ι → ℝ) (r : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β)) r)
    (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hi : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
      (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times) i) :
    r ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
      (physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times) i :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (physicalCkgNodeEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    (CFC.sqrt (hermGibbs H hH β))
    (physicalCkgNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    r _ hgap (ne_of_gt hi) _
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)

/-- Every nonzero node-parent eigenoperator is HS orthogonal to the same
Gibbs square root. -/
theorem physicalCkgNodeParent_eigenvector_orthogonal {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (weights times : ι → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    {lam : ℂ} (hlam : lam ≠ 0)
    (heig : physicalCkgNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X =
      lam • X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _
    (physicalCkgNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    _ X (physicalCkgNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    hlam heig

/-! ### The actual node gap dominates the original plain gap -/

/-- For any probability-weighted finite positive node rule, the actual minimum
positive node spectrum is at least the original actual plain positive gap.
The form-gap premise is the already proved plain lower bound, not a new
desired-eigenvalue hypothesis. -/
theorem physicalLocalPauliCkgNodePositiveGap_ge_plain {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hpos : ∃ i, 0 < weights i)
    (hmass : ∑ i, weights i = 1) :
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgNodePositiveGap n H hH β weights times := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliCkgNode_positiveSpectrum_nonempty hn H hH hβ weights times hw hpos)
  intro i hi
  exact physicalLocalPauliCkgNode_eigenvalues_ge_formGap H hH weights times
    (physicalLocalPauliCkgPlainPositiveGap n H hH β)
    (physicalLocalPauliCkgNodeEnergy_plainPositiveGap_lower hn H hH hβ weights times hw hmass)
    i hi

end QuantumAlgorithmResearch.GibbsParentHamiltonian

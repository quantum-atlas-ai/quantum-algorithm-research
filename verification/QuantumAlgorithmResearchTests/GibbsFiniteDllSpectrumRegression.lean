import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllSpectrum
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Strict consumers of the explicit finite DLL grid parent and its actual gap

Independent restatement of `FiniteTimeDllSpectrum`. The physical space stays
the full complex operator space, the source stays the original normalized `3n`
local Pauli family, and the state stays `hermGibbs`. Repeated Bohr pairs stay
inside `parentGramFamOp`; its coefficient is the rank-one product of
`dllGaussianFilter`, and the original plain half mass is the `/ 2` already in
that Gram operator. Uniform-grid endpoints quantify only `0 < n`, Hermitian
`H`, and `0 < β`: the frequency left inverse is built inside the existing grid
energy theorem, and these statements do not take an external left inverse,
rank, kernel, commutation, or `hcmp` hypothesis.

Coherent repeated-label cancellation is already consumed by
`GibbsFiniteDllNodesRegression`; this file reuses the uniform-grid energy
transport once. The `n = 0` statements are the empty-proposal boundary: the
parent map and `sourcePositiveGap` are zero. There is no theorem named
`sourcePositiveGap_zero`; the public API used here is
`sourcePositiveGap_eq_zero_of_empty` together with `sourcePositiveGap_pos_iff`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

section LiteralRestatements

example {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (weights times : ι → ℝ) (X : Operator D) :
    physicalDllNodeEnergy H hH β A weights times X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllNodeParentOp H hH β A weights times X)).re :=
  physicalDllNodeEnergy_eq_parentOp H hH β A weights times X

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalDllUniformGridEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllUniformGridParentOp H hH β A X)).re :=
  physicalDllUniformGridEnergy_eq_parentOp H hH β A X

example {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (weights times : ι → ℝ) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllNodeParentOp H hH β A weights times) :=
  physicalDllNodeParentOp_selfAdjoint H hH β A weights times

example {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (weights times : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllNodeParentOp H hH β A weights times X)).re :=
  physicalDllNodeParentOp_nonneg H hH β A weights times hw X

example {D : ℕ} {P ι : Type*} [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (weights times : ι → ℝ) :
    physicalDllNodeParentOp H hH β A weights times (CFC.sqrt (hermGibbs H hH β)) = 0 :=
  physicalDllNodeParentOp_gibbsRoot H hH β A weights times

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllUniformGridParentOp H hH β A) :=
  physicalDllUniformGridParentOp_selfAdjoint H hH β A

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllUniformGridParentOp H hH β A X)).re :=
  physicalDllUniformGridParentOp_nonneg H hH β A X

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    physicalDllUniformGridParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 :=
  physicalDllUniformGridParentOp_gibbsRoot H hH β A

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllUniformGridParentOp_eq_zero_iff hn H hH hβ X

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliDllUniformGridParentOp_ker hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ≠ 0 :=
  physicalLocalPauliDllUniformGridParentOp_ne_zero hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  physicalLocalPauliDllUniformGrid_positiveSpectrum_nonempty hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllUniformGridPositiveGap n H hH β :=
  physicalLocalPauliDllUniformGridPositiveGap_pos hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
        physicalLocalPauliDllUniformGridPositiveGap n H hH β :=
  physicalLocalPauliDllUniformGridPositiveGap_attained hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliDllUniformGridPositiveGap n H hH β) :=
  physicalLocalPauliDllUniformGridPositiveGap_formGap hn H hH hβ

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0 ∧
      physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliDllUniformGridPositiveGap n H hH β : ℂ) • X :=
  physicalLocalPauliDllUniformGrid_gap_hsUnit_eigenoperator hn H hH hβ

/-- The one energy transport reused from the grid kernel. Its statement has no
external left inverse; repeated-label recovery stays in the earlier consumer. -/
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ X

end LiteralRestatements

section RankOneGrid

theorem gfsr_dllGaussianFilter_rankOne (β ν μ : ℝ) :
    dllGaussianFilter β ν * dllGaussianFilter β μ =
      Real.exp (-(β ^ 2 * ν ^ 2) / 8) * Real.exp (-(β ^ 2 * μ ^ 2) / 8) := by
  unfold dllGaussianFilter
  rfl

theorem gfsr_rankOneHalfMass_apply {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : (Fin D × Fin D) → Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin D × Fin D =>
          dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
            dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
        (hermGibbs H hH β) A X =
      ∑ a, ∑ b,
        (((dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
            dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b)) / 2 : ℝ) : ℂ) •
          Qatlib.Concepts.GibbsSource.CkgBounds.parentFactorAdj (hermGibbs H hH β) (A a)
            (parentFactor (hermGibbs H hH β) (A b) X) :=
  Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply _ _ _ _

theorem gfsr_nodeParent_eq_rankOneSum {D : ℕ} {P ι : Type*}
    [Fintype P] [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (weights times : ι → ℝ) :
    physicalDllNodeParentOp H hH β A weights times =
      ∑ i, ((weights i : ℝ) : ℂ) • ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin D × Fin D =>
          dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
            dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
        (hermGibbs H hH β)
        (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) (times i)
          (hermPhysicalBohrFamily H hH (A p))) :=
  rfl

theorem gfsr_uniformGridParent_explicit {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    physicalDllUniformGridParentOp H hH β A =
      physicalDllNodeParentOp H hH β A
        (fun _ : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))) =>
          1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ))
        (fun i => (i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH)) :=
  rfl

end RankOneGrid

section ConcreteHamiltonians

theorem gfsr_localPauliY_eq_iXZ :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0 = Complex.I • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX 1 0 * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ 1 0) := rfl

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllUniformGridParentOp (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β) :=
  physicalLocalPauliDllUniformGridParentOp_eq_zero_iff (by norm_num) _ _ hβ X

example {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllUniformGridPositiveGap 1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β :=
  physicalLocalPauliDllUniformGridPositiveGap_pos (by norm_num) _ _ hβ

theorem gfsr_localPauliY_formGap {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalDllUniformGridEnergy (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1))
      (CFC.sqrt (hermGibbs (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β))
      (physicalLocalPauliDllUniformGridPositiveGap 1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β) :=
  physicalLocalPauliDllUniformGridPositiveGap_formGap (by norm_num) _ _ hβ

example {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β)) X = 0 ∧
      physicalDllUniformGridParentOp (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X =
        (physicalLocalPauliDllUniformGridPositiveGap 1 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β : ℂ) • X :=
  physicalLocalPauliDllUniformGrid_gap_hsUnit_eigenoperator (by norm_num) _ _ hβ

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllUniformGridParentOp (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        Matrix.isHermitian_zero β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β) :=
  physicalLocalPauliDllUniformGridParentOp_eq_zero_iff (by norm_num) _ _ hβ X

example {β : ℝ} (hβ : 0 < β) :
    0 < physicalLocalPauliDllUniformGridPositiveGap 1
      (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β :=
  physicalLocalPauliDllUniformGridPositiveGap_pos (by norm_num) _ _ hβ

theorem gfsr_zeroH_hsUnit {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1),
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = 1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
        Matrix.isHermitian_zero β)) X = 0 ∧
      physicalDllUniformGridParentOp (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1))
          Matrix.isHermitian_zero β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X =
        (physicalLocalPauliDllUniformGridPositiveGap 1
          (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) Matrix.isHermitian_zero β : ℂ) • X :=
  physicalLocalPauliDllUniformGrid_gap_hsUnit_eigenoperator (by norm_num) _ _ hβ

theorem gfsr_complexGibbsMultiple_parent_zero {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) (c : ℂ) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalDllUniformGridParentOp_gibbsRoot, smul_zero]

theorem gfsr_complexGibbsMultiple_energy_zero {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) (c : ℂ) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [physicalDllUniformGridEnergy_eq_parentOp, gfsr_complexGibbsMultiple_parent_zero]
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

end ConcreteHamiltonians

section EmptyProposalBoundary

theorem gfsr_zeroSites_energy_zero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  unfold physicalDllUniformGridEnergy physicalDllNodeEnergy
  refine Finset.sum_eq_zero fun i _ => ?_
  have htime : physicalDllTimePlainEnergy H hH β
      ((i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH))
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
    unfold physicalDllTimePlainEnergy
    refine Finset.sum_eq_zero fun p _ => Fin.elim0 p.1
  rw [htime, mul_zero]

theorem gfsr_zeroSites_parentOp_zero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) = 0 := by
  unfold physicalDllUniformGridParentOp physicalDllNodeParentOp
  refine Finset.sum_eq_zero fun i _ => ?_
  have hinner : (∑ p : Fin 0 × Fin 3, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
      (fun a b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) =>
        dllGaussianFilter β (hermPhysicalBohrFrequencies H hH a) *
          dllGaussianFilter β (hermPhysicalBohrFrequencies H hH b))
      (hermGibbs H hH β)
      (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH)
        ((i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH))
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0 p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => Fin.elim0 p.1
  rw [hinner, smul_zero]

/-- Empty `3·0` proposals: the zero parent has empty positive spectrum, so the
actual gap object is zero and is not strictly positive. -/
theorem gfsr_zeroSites_gap_eq_zero
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllUniformGridPositiveGap 0 H hH β = 0 ∧
      ¬ 0 < physicalLocalPauliDllUniformGridPositiveGap 0 H hH β := by
  let L := physicalDllUniformGridParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0)
  let hL := physicalDllUniformGridParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0)
  have hzero : L = 0 := gfsr_zeroSites_parentOp_zero H hH β
  have hempty : ¬ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum L hL).Nonempty := by
    intro hne
    obtain ⟨i, hi⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff L hL).mp hne
    have hmat : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix L = 0 := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff L).mpr hzero
    have heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL = 0 :=
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian L hL).eigenvalues_eq_zero_iff.mpr hmat
    have hi0 : (0 : ℝ) < 0 := by simpa only [heig, Pi.zero_apply] using hi
    exact lt_irrefl 0 hi0
  have hgap : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL = 0 :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty L hL hempty
  refine ⟨?_, ?_⟩
  · simpa [physicalLocalPauliDllUniformGridPositiveGap, L, hL] using hgap
  · intro hpos
    have hpos' : 0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL := by
      simpa [physicalLocalPauliDllUniformGridPositiveGap, L, hL] using hpos
    rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos_iff] at hpos'
    exact hempty hpos'

end EmptyProposalBoundary

#print axioms physicalDllNodeEnergy_eq_parentOp
#print axioms physicalDllNodeParentOp_selfAdjoint
#print axioms physicalDllNodeParentOp_nonneg
#print axioms physicalDllNodeParentOp_gibbsRoot
#print axioms physicalDllUniformGridEnergy_eq_parentOp
#print axioms physicalDllUniformGridParentOp_selfAdjoint
#print axioms physicalDllUniformGridParentOp_nonneg
#print axioms physicalDllUniformGridParentOp_gibbsRoot
#print axioms physicalLocalPauliDllUniformGridParentOp_eq_zero_iff
#print axioms physicalLocalPauliDllUniformGridParentOp_ker
#print axioms physicalLocalPauliDllUniformGridParentOp_ne_zero
#print axioms physicalLocalPauliDllUniformGrid_positiveSpectrum_nonempty
#print axioms physicalLocalPauliDllUniformGridPositiveGap_pos
#print axioms physicalLocalPauliDllUniformGridPositiveGap_attained
#print axioms physicalLocalPauliDllUniformGridPositiveGap_formGap
#print axioms physicalLocalPauliDllUniformGrid_gap_hsUnit_eigenoperator
#print axioms physicalLocalPauliDllUniformGridEnergy_eq_zero_iff
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos_iff
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff
#print axioms Matrix.IsHermitian.eigenvalues_eq_zero_iff
#print axioms gfsr_dllGaussianFilter_rankOne
#print axioms gfsr_rankOneHalfMass_apply
#print axioms gfsr_nodeParent_eq_rankOneSum
#print axioms gfsr_uniformGridParent_explicit
#print axioms gfsr_localPauliY_eq_iXZ
#print axioms gfsr_localPauliY_formGap
#print axioms gfsr_zeroH_hsUnit
#print axioms gfsr_complexGibbsMultiple_parent_zero
#print axioms gfsr_complexGibbsMultiple_energy_zero
#print axioms gfsr_zeroSites_energy_zero
#print axioms gfsr_zeroSites_parentOp_zero
#print axioms gfsr_zeroSites_gap_eq_zero

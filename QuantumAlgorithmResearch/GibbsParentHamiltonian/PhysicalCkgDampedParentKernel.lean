module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CkgDampedKernel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgParentKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The actual complete CKG damped parent and its common Gibbs kernel

The damped source has no additional `1/2` in its Gram coefficients, so the
pinned Frozen `parentGramFamOp` is multiplied by exactly two. The complete
source energy is proved equal to the resulting linear map's quadratic form.
For the original normalized local Pauli family, its kernel agrees with the
plain parent's kernel and with the same Gibbs square-root line. No uniform
comparison or quantitative gap follows from this kernel equality alone.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The explicit complete parent of the original CKG damped source. -/
noncomputable def physicalCkgDampedParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) : Operator D →ₗ[ℂ] Operator D :=
  ∑ p, (2 : ℂ) • Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D =>
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
        (hermPhysicalBohrFrequencies H hH b) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a -
        hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))

/-- Exact source-to-operator identity, including the damped normalization factor two. -/
theorem physicalCkgDampedEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgDampedParentOp H hH β A X)).re := by
  unfold physicalCkgDampedEnergy physicalCkgDampedParentOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply (Qatlib.Concepts.GibbsSource.CkgBounds.wdampedForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b)) β
    (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X).trans
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  simp [Complex.mul_re]

theorem physicalCkgDampedParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgDampedParentOp H hH β A X)).re := by
  rw [← physicalCkgDampedEnergy_eq_parentOp]
  exact physicalCkgDampedEnergy_nonneg H hH hβ A X

/-- Every component annihilates the Gibbs square root before the complete sum is taken. -/
theorem physicalCkgDampedParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) :
    physicalCkgDampedParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalCkgDampedParentOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  suffices h : Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
      (fun a b : Fin D × Fin D =>
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
          (hermPhysicalBohrFrequencies H hH b) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a -
          hermPhysicalBohrFrequencies H hH b))
      (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))
      (CFC.sqrt (hermGibbs H hH β)) = 0 by rw [h, smul_zero]
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [parentFactor_sqrt (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), map_zero, smul_zero]

theorem physicalCkgDampedParentOp_smul_gibbsRoot
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalCkgDampedParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalCkgDampedParentOp_gibbsRoot, smul_zero]

/-- Exact kernel of the original complete normalized Pauli CKG damped parent. -/
theorem physicalLocalPauliCkgDampedParentOp_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliCkgDampedEnergy_eq_zero_iff hn H hH hβ X).mp
    rw [physicalCkgDampedEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalCkgDampedParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

theorem physicalLocalPauliCkgDampedParentOp_ker {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker, physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ X,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

/-- Equality of the actual complete plain and damped parent linear-map kernels. -/
theorem physicalLocalPauliCkgDampedParentOp_ker_eq_plain {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      LinearMap.ker (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) := by
  rw [physicalLocalPauliCkgDampedParentOp_ker hn H hH hβ,
    physicalLocalPauliCkgPlainParentOp_ker hn H hH hβ]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

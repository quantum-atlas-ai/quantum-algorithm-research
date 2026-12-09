module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The actual complete CKG plain parent Gram operator and its kernel

This is the sum of the pinned Frozen `parentGramFamOp` for the original
physical proposals and all their ordered spectral components. Its quadratic
form is exactly `physicalCkgPlainEnergy`, with the same source weight and
normalization. The complete normalized Pauli instance has precisely the
Gibbs square-root line as its linear-map kernel. No quantitative spectral
gap or physical-generator identification is asserted.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The original complete source's explicit parent Gram operator. -/
noncomputable def physicalCkgPlainParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) : Operator D →ₗ[ℂ] Operator D :=
  ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β
      (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))

/-- The actual source energy is the quadratic form of the complete parent operator. -/
theorem physicalCkgPlainEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalCkgPlainEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgPlainParentOp H hH β A X)).re := by
  unfold physicalCkgPlainEnergy physicalCkgPlainParentOp
  simp only [LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b))
    (hermPhysicalBohrFamily H hH (A p)) X

theorem physicalCkgPlainParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalCkgPlainParentOp H hH β A X)).re := by
  rw [← physicalCkgPlainEnergy_eq_parentOp]
  exact physicalCkgPlainEnergy_nonneg H hH hβ A X

/-- Frustration-freeness in the explicit linear-map representation. -/
theorem physicalCkgPlainParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) :
    physicalCkgPlainParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalCkgPlainParentOp
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [parentFactor_sqrt (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), map_zero, smul_zero]

theorem physicalCkgPlainParentOp_smul_gibbsRoot
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalCkgPlainParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalCkgPlainParentOp_gibbsRoot, smul_zero]

/-- Exact kernel of the complete physical CKG plain parent operator. -/
theorem physicalLocalPauliCkgPlainParentOp_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X).mp
    rw [physicalCkgPlainEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalCkgPlainParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

/-- The linear-map kernel is exactly the complex span of the same Gibbs square root. -/
theorem physicalLocalPauliCkgPlainParentOp_ker {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker, physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ X,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian

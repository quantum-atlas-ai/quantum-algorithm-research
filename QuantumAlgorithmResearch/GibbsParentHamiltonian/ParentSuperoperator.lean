module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgDampedParentKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator

@[expose] public section

/-!
# Complete CKG parents as Hermitian positive semidefinite matrices

The matrix below represents the existing complete linear map on all D²
matrix units. Both source normalizations are inherited without alteration.
No compression, discarded spectral mode, or extra kernel premise is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem physicalCkgPlainParentOp_selfAdjoint {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalCkgPlainParentOp H hH β A) := by
  intro X Y
  simp only [physicalCkgPlainParentOp, LinearMap.sum_apply,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right]
  apply Finset.sum_congr rfl
  intro p _
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian _) _
    (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β _ _) _ X Y

theorem physicalCkgDampedParentOp_selfAdjoint {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalCkgDampedParentOp H hH β A) := by
  intro X Y
  simp only [physicalCkgDampedParentOp, LinearMap.sum_apply,
    LinearMap.smul_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  apply Finset.sum_congr rfl
  intro p _
  have hw : ∀ a b : Fin D × Fin D,
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
          (hermPhysicalBohrFrequencies H hH b) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a - hermPhysicalBohrFrequencies H hH b) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH b)
          (hermPhysicalBohrFrequencies H hH a) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH b - hermPhysicalBohrFrequencies H hH a) := by
    intro a b
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_symm β]
    congr 1
    rw [show hermPhysicalBohrFrequencies H hH a - hermPhysicalBohrFrequencies H hH b =
        -(hermPhysicalBohrFrequencies H hH b - hermPhysicalBohrFrequencies H hH a) by ring,
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  have hsym := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    _ hw (hermPhysicalBohrFamily H hH (A p)) X Y
  simpa using congrArg (fun z : ℂ => (2 : ℂ) * z) hsym

theorem physicalCkgPlainParentMatrix_posSemidef {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgPlainParentOp H hH β A)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_posSemidef _ (physicalCkgPlainParentOp_selfAdjoint H hH β A)
    (physicalCkgPlainParentOp_nonneg H hH hβ A)

theorem physicalCkgDampedParentMatrix_posSemidef {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalCkgDampedParentOp H hH β A)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_posSemidef _ (physicalCkgDampedParentOp_selfAdjoint H hH β A)
    (physicalCkgDampedParentOp_nonneg H hH hβ A)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ParentSuperoperator
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechTimeSource
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingDllKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
public import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator

@[expose] public section

/-!
# Complete physical DLL parents in the original operator space

Both parent maps use every original proposal and every ordered Bohr component.
Their quadratic forms equal the existing physical DLL source energies. The
plain coefficients carry the original half mass inside `parentGramFamOp`,
whereas the damped map has the required factor two. No model comparison or
kernel condition is inserted into these definitions.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The exact rank-one coefficient already used by the Gaussian DLL source. -/
noncomputable def dllSourceWeight (β ν μ : ℝ) : ℝ :=
  dllGaussianFilter β ν * dllGaussianFilter β μ

theorem dllSourceWeight_symm (β ν μ : ℝ) :
    dllSourceWeight β ν μ = dllSourceWeight β μ ν :=
  mul_comm _ _

/-- Positivity before summing proposals, at arbitrary real beta. -/
theorem dllGaussianPlainForm_re_nonneg {ι : Type*} [Fintype ι]
    (β : ℝ) (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    0 ≤ (dllGaussianPlainForm β ρ ν A X).re := by
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered]
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg
    (parentFactor ρ (filteredBohrSum (dllGaussianFilter β) ν A) X)
  rw [Complex.mul_re, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re]
  norm_num
  linarith

theorem dllGaussianDampedForm_re_eq_sechAverage {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    (dllGaussianDampedForm β ρ ν A X).re = ∫ t : ℝ,
      (2 * sechTimeDensity β t) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re :=
  wdampedForm_re_eq_sechAverage hβ
    (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X

theorem dllGaussianDampedForm_re_nonneg {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    0 ≤ (dllGaussianDampedForm β ρ ν A X).re := by
  rw [dllGaussianDampedForm_re_eq_sechAverage hβ]
  exact integral_nonneg fun t => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    (dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν t A) X)

theorem physicalDllDampedEnergy_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ physicalDllDampedEnergy H hH β A X := by
  unfold physicalDllDampedEnergy
  exact Finset.sum_nonneg fun p _ => dllGaussianDampedForm_re_nonneg hβ
    (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X

/-- The original complete source's explicit parent Gram operator. -/
noncomputable def physicalDllPlainParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) : Operator D →ₗ[ℂ] Operator D :=
  ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D => dllSourceWeight β
      (hermPhysicalBohrFrequencies H hH a) (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))

/-- The actual source energy is the quadratic form of the complete parent operator. -/
theorem physicalDllPlainEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalDllPlainEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllPlainParentOp H hH β A X)).re := by
  unfold physicalDllPlainEnergy physicalDllPlainParentOp
  simp only [LinearMap.sum_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b => dllSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b))
    (hermPhysicalBohrFamily H hH (A p)) X

theorem physicalDllPlainParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllPlainParentOp H hH β A X)).re := by
  rw [← physicalDllPlainEnergy_eq_parentOp]
  exact physicalDllPlainEnergy_nonneg H hH β A X

/-- Frustration-freeness in the explicit linear-map representation. -/
theorem physicalDllPlainParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) :
    physicalDllPlainParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalDllPlainParentOp
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [parentFactor_sqrt (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), map_zero, smul_zero]

theorem physicalDllPlainParentOp_smul_gibbsRoot
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalDllPlainParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalDllPlainParentOp_gibbsRoot, smul_zero]

/-- The explicit complete parent of the original DLL damped source. -/
noncomputable def physicalDllDampedParentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) : Operator D →ₗ[ℂ] Operator D :=
  ∑ p, (2 : ℂ) • Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
    (fun a b : Fin D × Fin D =>
      dllSourceWeight β (hermPhysicalBohrFrequencies H hH a)
        (hermPhysicalBohrFrequencies H hH b) *
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a -
        hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p))

/-- Exact source-to-operator identity, including the damped normalization factor two. -/
theorem physicalDllDampedEnergy_eq_parentOp (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalDllDampedEnergy H hH β A X =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllDampedParentOp H hH β A X)).re := by
  unfold physicalDllDampedEnergy physicalDllDampedParentOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply (Qatlib.Concepts.GibbsSource.CkgBounds.wdampedForm_eq_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    (fun a b => dllSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b)) β
    (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X).trans
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  simp [Complex.mul_re]

theorem physicalDllDampedParentOp_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (physicalDllDampedParentOp H hH β A X)).re := by
  rw [← physicalDllDampedEnergy_eq_parentOp]
  exact physicalDllDampedEnergy_nonneg H hH hβ A X

/-- Every component annihilates the Gibbs square root before the complete sum is taken. -/
theorem physicalDllDampedParentOp_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) :
    physicalDllDampedParentOp H hH β A (CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalDllDampedParentOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro p _
  suffices h : Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
      (fun a b : Fin D × Fin D =>
        dllSourceWeight β (hermPhysicalBohrFrequencies H hH a)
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

theorem physicalDllDampedParentOp_smul_gibbsRoot
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalDllDampedParentOp H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  rw [map_smul, physicalDllDampedParentOp_gibbsRoot, smul_zero]

theorem physicalDllPlainParentOp_selfAdjoint {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllPlainParentOp H hH β A) := by
  intro X Y
  simp only [physicalDllPlainParentOp, LinearMap.sum_apply,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right]
  apply Finset.sum_congr rfl
  intro p _
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian _) _
    (fun a b => dllSourceWeight_symm β _ _) _ X Y

theorem physicalDllDampedParentOp_selfAdjoint {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (physicalDllDampedParentOp H hH β A) := by
  intro X Y
  simp only [physicalDllDampedParentOp, LinearMap.sum_apply,
    LinearMap.smul_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right]
  apply Finset.sum_congr rfl
  intro p _
  have hw : ∀ a b : Fin D × Fin D,
      dllSourceWeight β (hermPhysicalBohrFrequencies H hH a)
          (hermPhysicalBohrFrequencies H hH b) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH a - hermPhysicalBohrFrequencies H hH b) =
      dllSourceWeight β (hermPhysicalBohrFrequencies H hH b)
          (hermPhysicalBohrFrequencies H hH a) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (hermPhysicalBohrFrequencies H hH b - hermPhysicalBohrFrequencies H hH a) := by
    intro a b
    rw [dllSourceWeight_symm β]
    congr 1
    rw [show hermPhysicalBohrFrequencies H hH a - hermPhysicalBohrFrequencies H hH b =
        -(hermPhysicalBohrFrequencies H hH b - hermPhysicalBohrFrequencies H hH a) by ring,
      Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_neg]
  have hsym := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSelfAdjoint_parentGramFamOp (Qatlib.Concepts.GibbsSource.CkgBounds.fourthRoot_isHermitian (hermGibbs H hH β))
    _ hw (hermPhysicalBohrFamily H hH (A p)) X Y
  simpa using congrArg (fun z : ℂ => (2 : ℂ) * z) hsym

theorem physicalDllPlainParentMatrix_posSemidef {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllPlainParentOp H hH β A)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_posSemidef _ (physicalDllPlainParentOp_selfAdjoint H hH β A)
    (physicalDllPlainParentOp_nonneg H hH β A)

theorem physicalDllDampedParentMatrix_posSemidef {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (physicalDllDampedParentOp H hH β A)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_posSemidef _ (physicalDllDampedParentOp_selfAdjoint H hH β A)
    (physicalDllDampedParentOp_nonneg H hH hβ A)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

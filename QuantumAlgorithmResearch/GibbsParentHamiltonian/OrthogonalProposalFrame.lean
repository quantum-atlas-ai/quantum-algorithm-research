import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteClockMomentTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! Orthogonal changes of the physical proposal family preserve the pooled Gram entry
at every pair of Bohr labels. In particular they preserve the true source and node
energies even if individual transformed proposals have additional Bohr support. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P Q I J : Type*} [Fintype P] [Fintype Q] [Fintype I] [Fintype J]

/-- Mix proposals using a real matrix; rectangular matrices are permitted. -/
noncomputable def realProposalMix (M : P → Q → ℝ) (A : Q → Operator D) (p : P) : Operator D :=
  ∑ q, (M p q : ℂ) • A q

/-- Only orthonormality of the columns is needed. -/
def ProposalFrameOrthogonal [DecidableEq Q] (M : P → Q → ℝ) : Prop :=
  ∀ i j, ∑ p, M p i * M p j = if i = j then 1 else 0

private theorem triple_exchange (f : P → I → J → ℂ) :
    ∑ p, ∑ i, ∑ j, f p i j = ∑ i, ∑ j, ∑ p, f p i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Real column orthogonality preserves mixed Hilbert-Schmidt pairings.
The two families need not coincide. -/
theorem hsInner_sum_realProposalMix [DecidableEq Q] (M : P → Q → ℝ)
    (hM : ProposalFrameOrthogonal M) (A B : Q → Operator D) :
    (∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (realProposalMix M A p) (realProposalMix M B p)) =
      ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A i) (B i) := by
  classical
  have hc (i j : Q) : (∑ p, (M p i : ℂ) * (M p j : ℂ)) =
      if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using congrArg Complex.ofReal (hM i j)
  simp only [realProposalMix, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, ← mul_assoc]
  rw [triple_exchange]
  simp only [← Finset.sum_mul, hc, ite_mul, one_mul, zero_mul]
  simp

/-- Bohr projection at a single energy-basis label is linear in its proposal. -/
theorem hermPhysicalBohrFamily_sum_proposals (H : Operator D) (hH : H.IsHermitian)
    (A : Q → Operator D) (i : Fin D × Fin D) :
    hermPhysicalBohrFamily H hH (∑ j, A j) i = ∑ j, hermPhysicalBohrFamily H hH (A j) i := by
  have he : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (∑ j, A j) = ∑ j, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A j) := by
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_sum, Finset.sum_mul]
  simp only [hermPhysicalBohrFamily, he, fullMatrixUnitFamily, matrixUnitBohrFamily,
    Matrix.sum_apply, Finset.sum_smul, hermPhysicalCoordinates_sum]

omit [Fintype P] in
/-- The individual parent-factor coordinates mix with exactly the same matrix. -/
theorem parentFactor_bohr_realProposalMix (H : Operator D) (hH : H.IsHermitian)
    (ρ X : Operator D) (M : P → Q → ℝ) (A : Q → Operator D) (p : P) (i : Fin D × Fin D) :
    parentFactor ρ (hermPhysicalBohrFamily H hH (realProposalMix M A p) i) X =
      realProposalMix M (fun q => parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X) p := by
  simp only [realProposalMix, hermPhysicalBohrFamily_sum_proposals, hermPhysicalBohrFamily_smul,
    Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul]

/-- Complete physical Gram invariance is pairwise in the Bohr labels, not
pairwise in proposal labels. -/
theorem physicalBohrGram_realProposalMix [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (ρ X : Operator D) (M : P → Q → ℝ) (hM : ProposalFrameOrthogonal M) (A : Q → Operator D)
    (i j : Fin D × Fin D) :
    (∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (hermPhysicalBohrFamily H hH (realProposalMix M A p) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (realProposalMix M A p) j) X)) =
    ∑ q, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
  simp only [parentFactor_bohr_realProposalMix]
  exact hsInner_sum_realProposalMix M hM _ _

private theorem physicalGram_weighted [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (ρ X : Operator D) (M : P → Q → ℝ) (hM : ProposalFrameOrthogonal M) (A : Q → Operator D)
    (c : (Fin D × Fin D) → (Fin D × Fin D) → ℂ) :
    (∑ p, ∑ i, ∑ j, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (realProposalMix M A p) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (realProposalMix M A p) j) X)) =
    ∑ q, ∑ i, ∑ j, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
  calc
    _ = _ := triple_exchange _
    _ = ∑ i, ∑ j, ∑ q, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
        simp only [← Finset.mul_sum, physicalBohrGram_realProposalMix H hH ρ X M hM A]
    _ = _ := (triple_exchange _).symm

theorem physicalDllTimePlainEnergy_realProposalMix [DecidableEq Q] (H : Operator D)
    (hH : H.IsHermitian) (β t : ℝ) (M : P → Q → ℝ) (hM : ProposalFrameOrthogonal M)
    (A : Q → Operator D) (X : Operator D) :
    physicalDllTimePlainEnergy H hH β t (realProposalMix M A) X =
      physicalDllTimePlainEnergy H hH β t A X := by
  unfold physicalDllTimePlainEnergy
  rw [← Complex.re_sum, ← Complex.re_sum]
  apply congrArg Complex.re
  simp only [dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily,
    Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase, ← mul_assoc]
  exact physicalGram_weighted H hH _ X M hM A _

theorem physicalCkgDampedEnergy_realProposalMix [DecidableEq Q] (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (M : P → Q → ℝ) (hM : ProposalFrameOrthogonal M)
    (A : Q → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β (realProposalMix M A) X =
      physicalCkgDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy
  rw [← Complex.re_sum, ← Complex.re_sum]
  apply congrArg Complex.re
  exact physicalGram_weighted H hH _ X M hM A _

theorem physicalDllNodeEnergy_realProposalMix [DecidableEq Q] (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (M : P → Q → ℝ) (hM : ProposalFrameOrthogonal M)
    (A : Q → Operator D) (weights times : I → ℝ) (X : Operator D) :
    physicalDllNodeEnergy H hH β (realProposalMix M A) weights times X =
      physicalDllNodeEnergy H hH β A weights times X := by
  unfold physicalDllNodeEnergy
  simp only [physicalDllTimePlainEnergy_realProposalMix H hH β _ M hM A X]

#print axioms physicalCkgDampedEnergy_realProposalMix
#print axioms physicalDllTimePlainEnergy_realProposalMix

end QuantumAlgorithmResearch.GibbsParentHamiltonian

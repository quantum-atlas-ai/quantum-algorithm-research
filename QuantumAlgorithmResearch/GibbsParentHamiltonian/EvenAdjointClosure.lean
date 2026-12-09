import QuantumAlgorithmResearch.GibbsParentHamiltonian.OrthogonalProposalFrame
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliIteratedLocalControl
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianProposal
import Qatlib.Concepts.GibbsSource.SourceForms.FrequencyPushforward
import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
import Mathlib.Analysis.Matrix.PosDef
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport


/-! Physical two-frequency comparison after diagonalizing the square of ad H
on the proposal label space. All ordered energy-basis labels and original
Pauli sources are kept in the resulting comparisons. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]

/-- Squared-commutator eigensources have only the two indicated Bohr
frequencies, even if there are repeated energy levels. -/
theorem evenAdjoint_active (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (ω : ℝ)
    (hA : hamiltonianCommutatorIterate H 2 A = ((ω^2:ℝ):ℂ) • A)
    (i : Fin D × Fin D) (hi : hermPhysicalBohrFamily H hH A i ≠ 0) :
    hermPhysicalBohrFrequencies H hH i = ω ∨ hermPhysicalBohrFrequencies H hH i = -ω := by
  have he : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i.1 i.2 ≠ 0 := by
    intro hz
    apply hi
    simp [hermPhysicalBohrFamily, fullMatrixUnitFamily, matrixUnitBohrFamily, hz, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
  have h := hermEnergyCoordinates_commutatorIterate_entry H hH A 2 i.1 i.2
  rw [hA, hermEnergyCoordinates_smul, Matrix.smul_apply, smul_eq_mul] at h
  have hs : (ω^2:ℝ) = (hH.eigenvalues i.1-hH.eigenvalues i.2)^2 := by
    have hh := mul_right_cancel₀ he h
    exact_mod_cast hh
  change hH.eigenvalues i.1 - hH.eigenvalues i.2 = ω ∨ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with e|e
  · exact Or.inl e
  · exact Or.inr e

/-- The actual Gaussian acts as a scalar on a squared-commutator eigensource. -/
theorem evenAdjoint_filtered (H : Operator D) (hH : H.IsHermitian) (β ω : ℝ) (A : Operator D)
    (hA : hamiltonianCommutatorIterate H 2 A = ((ω^2:ℝ):ℂ) • A) :
    physicalFilteredProposal H hH β A = (dllGaussianFilter β ω : ℂ) • A := by
  apply hermEnergyCoordinates_injective H hH
  ext i j
  rw [hermEnergyCoordinates_physicalFilteredProposal,hermEnergyCoordinates_smul]
  change (dllGaussianFilter β (hH.eigenvalues i-hH.eigenvalues j):ℂ)*_ =
    (dllGaussianFilter β ω:ℂ) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j
  by_cases he : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j=0
  · simp [he]
  have h := hermEnergyCoordinates_commutatorIterate_entry H hH A 2 i j
  rw [hA,hermEnergyCoordinates_smul,Matrix.smul_apply,smul_eq_mul] at h
  have hs : ω^2=(hH.eigenvalues i-hH.eigenvalues j)^2 := by exact_mod_cast mul_right_cancel₀ he h
  simp only [dllGaussianFilter,hs]

private theorem active_bucket_plain (f : I → Fin 2) (v : Fin 2 → ℝ) (ν : I → ℝ) (ρ : Operator D)
    (A : I → Operator D) (ha : ∀ i, A i≠0 → ν i=v (f i)) (X : Operator D) (w : ℝ → ℝ → ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (ν i) (ν j)) ρ A X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (v i) (v j)) ρ (Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket f A) X := by
  rw [←Qatlib.Concepts.GibbsSource.SourceForms.wplainForm_pushforward f]
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : A i=0
  · simp [hi,Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  by_cases hj : A j=0
  · simp [hj,Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  simp only [ha i hi, ha j hj]

private theorem damped_as_plain (β : ℝ) (ρ : Operator D) (ν : I→ℝ) (A : I→Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν i) (ν j)*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν i-ν j))) ρ A X := by
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]

/-- The existing two-frequency kernel theorem applies to nonzero components;
the inactive energies need not be artificially restricted. -/
theorem ckgSource_three_halves_of_active_pair (β l r : ℝ) (ρ : Operator D) (ν : I→ℝ)
    (A : I→Operator D) (ha : ∀ i, A i≠0 → ν i=l ∨ ν i=r) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re ≤ (3/2:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re := by
  classical
  let f := fun i => if ν i=l then (0:Fin 2) else 1
  let v : Fin 2 → ℝ := ![l,r]
  have he (i : I) (hi : A i≠0) : ν i=v (f i) := by
    by_cases h : ν i=l
    · simp [f,h,v]
    · simpa [f,h,v] using (ha i hi).resolve_left h
  have hν (i : Fin 2) : v i=l ∨ v i=r := by fin_cases i <;> simp [v]
  have h := Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDomination_twoFreq (β:=β) l r v hν ρ (Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket f A) X
  rw [damped_as_plain] at h ⊢
  change _ ≤ _ * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm _ _ _ _).re at h ⊢
  rw [active_bucket_plain f v ν ρ A he X (fun a b => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β a b*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (a-b))),
    active_bucket_plain f v ν ρ A he X (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β)]
  exact h

theorem ckgSource_three_halves_of_active_two (β ω : ℝ) (ρ : Operator D) (ν : I→ℝ)
    (A : I→Operator D) (ha : ∀ i, A i≠0 → ν i=ω ∨ ν i= -ω) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re ≤ (3/2:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re :=
  ckgSource_three_halves_of_active_pair β ω (-ω) ρ ν A ha X

private theorem closureTripleSum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α→β→γ→ℂ) :
    (∑ p,∑ i,∑ j,F p i j) = ∑ i,∑ j,∑ p,F p i j := by
  rw [Finset.sum_comm];exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Plain CKG is also invariant under orthogonal mixing of proposals. -/
theorem physicalCkgPlainEnergy_realProposalMix [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (M : P→Q→ℝ) (hm : ProposalFrameOrthogonal M) (A : Q→Operator D) (X : Operator D) :
    physicalCkgPlainEnergy H hH β (realProposalMix M A) X = physicalCkgPlainEnergy H hH β A X := by
  classical
  unfold physicalCkgPlainEnergy
  rw [←Complex.re_sum,←Complex.re_sum]
  apply congrArg Complex.re
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm,Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm]
  rw [closureTripleSum (α:=P),closureTripleSum (α:=Q)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [←Finset.mul_sum, physicalBohrGram_realProposalMix H hH _ X M hm A]

/-- From an explicit orthogonal modal certificate of ad_H² to the complete
unrestricted-temperature CKG energy. The certificate contains no kernel,
gap, frequency truncation, or parent comparison premise. -/
theorem physicalCkg_three_halves_of_evenFrame [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : Q→Operator D) (M : P→Q→ℝ) (hm : ProposalFrameOrthogonal M) (ω : P→ℝ)
    (hA : ∀ p, hamiltonianCommutatorIterate H 2 (realProposalMix M A p)=
      ((ω p^2:ℝ):ℂ) • (realProposalMix M A p)) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ (3/2:ℝ)*physicalCkgPlainEnergy H hH β A X := by
  rw [←physicalCkgDampedEnergy_realProposalMix H hH β M hm A X,
    ←physicalCkgPlainEnergy_realProposalMix H hH β M hm A X]
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => ckgSource_three_halves_of_active_two β (ω p) _ _ _
    (fun i hi => evenAdjoint_active H hH _ _ (hA p) i hi) X

theorem physicalLocalPauliCkg_gap_three_halves_of_evenFrame {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β) (M : P→(Fin n×Fin 3)→ℝ) (hm : ProposalFrameOrthogonal M) (ω : P→ℝ)
    (hA : ∀ p, hamiltonianCommutatorIterate H 2 (realProposalMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p)=
      ((ω p^2:ℝ):ℂ) • (realProposalMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p)) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ (3/2)
    (by norm_num) (physicalCkg_three_halves_of_evenFrame H hH β _ M hm ω hA)
  linarith

/-- Complex isometries are required when polarization splits raising and lowering sources. -/
noncomputable def complexClosureMix (M : P→Q→ℂ) (A : Q→Operator D) (p : P) : Operator D :=
  ∑ q, M p q • A q

def ComplexClosureFrame [DecidableEq Q] (M : P→Q→ℂ) : Prop :=
  ∀ i j, ∑ p, M p i * (starRingEnd ℂ) (M p j) = if i=j then 1 else 0

theorem hsInner_complexClosureMix [DecidableEq Q] (M : P→Q→ℂ) (hM : ComplexClosureFrame M)
    (A B : Q→Operator D) :
    (∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (complexClosureMix M A p) (complexClosureMix M B p)) =
      ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A i) (B i) := by
  classical
  unfold ComplexClosureFrame at hM
  simp only [complexClosureMix,Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_left,Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sum_right,Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,Finset.mul_sum,←mul_assoc]
  rw [closureTripleSum]
  simp only [←Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, (if i=j then (1:ℂ) else 0)*Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A j) (B i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun z => z*Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A j) (B i)) (hM i j)
    _ = _ := by simp [ite_mul]

private theorem complexClosureGram [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (ρ X : Operator D) (M : P→Q→ℂ) (hm : ComplexClosureFrame M) (A : Q→Operator D)
    (i j : Fin D×Fin D) :
    (∑ p, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (hermPhysicalBohrFamily H hH (complexClosureMix M A p) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (complexClosureMix M A p) j) X)) =
    ∑ q, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
  simpa only [complexClosureMix, hermPhysicalBohrFamily_sum_proposals,hermPhysicalBohrFamily_smul,
    Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum,Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul] using hsInner_complexClosureMix M hm
    (fun q => parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
    (fun q => parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X)

private theorem complexClosureGram_weighted [DecidableEq Q] (H : Operator D) (hH : H.IsHermitian)
    (ρ X : Operator D) (M : P→Q→ℂ) (hm : ComplexClosureFrame M) (A : Q→Operator D)
    (c : (Fin D × Fin D) → (Fin D × Fin D) → ℂ) :
    (∑ p, ∑ i, ∑ j, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (complexClosureMix M A p) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (complexClosureMix M A p) j) X)) =
    ∑ q, ∑ i, ∑ j, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
  calc
    _ = _ := closureTripleSum _
    _ = ∑ i, ∑ j, ∑ q, c i j * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) i) X)
      (parentFactor ρ (hermPhysicalBohrFamily H hH (A q) j) X) := by
        simp only [←Finset.mul_sum, complexClosureGram H hH ρ X M hm A]
    _ = _ := (closureTripleSum _).symm

theorem physicalCkgDampedEnergy_complexClosureMix [DecidableEq Q] (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (M : P→Q→ℂ) (hm : ComplexClosureFrame M)
    (A : Q→Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β (complexClosureMix M A) X = physicalCkgDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy
  rw [←Complex.re_sum,←Complex.re_sum]
  exact congrArg Complex.re (complexClosureGram_weighted H hH _ X M hm A _)

theorem physicalCkgPlainEnergy_complexClosureMix [DecidableEq Q] (H : Operator D)
    (hH : H.IsHermitian) (β : ℝ) (M : P→Q→ℂ) (hm : ComplexClosureFrame M)
    (A : Q→Operator D) (X : Operator D) :
    physicalCkgPlainEnergy H hH β (complexClosureMix M A) X = physicalCkgPlainEnergy H hH β A X := by
  unfold physicalCkgPlainEnergy
  rw [←Complex.re_sum,←Complex.re_sum]
  exact congrArg Complex.re (complexClosureGram_weighted H hH _ X M hm A _)

/-- Every energy-basis row and column has at most one nonzero coefficient
after the proposal-label isometry. No bound on the total frequencies is needed. -/
theorem physicalCkg_three_halves_of_monomialFrame [NeZero D] [DecidableEq Q]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Q→Operator D)
    (M : P→Q→ℂ) (hm : ComplexClosureFrame M)
    (hs : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (complexClosureMix M A p)))
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ (3/2:ℝ)*physicalCkgPlainEnergy H hH β A X := by
  rw [←physicalCkgDampedEnergy_complexClosureMix H hH β M hm A,
    ←physicalCkgPlainEnergy_complexClosureMix H hH β M hm A]
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  simp_rw [ckgSourceDampedForm_hermPhysicalBohrFamily,ckgSourcePlainForm_hermPhysicalBohrFamily]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have he : ∀ A : Operator D, fullMatrixUnitFamily A = Qatlib.Concepts.GibbsSource.SourceForms.fullTransition A := by
    intro E; funext i
    exact smul_matUnit_one i.1 i.2 _
  rw [he]
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullMonomial_sourceDomination hH.eigenvalues β _ (hs p) _

theorem physicalLocalPauliCkg_gap_three_halves_of_monomialFrame {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0<β)
    (M : P→(Fin n×Fin 3)→ℂ) (hm : ComplexClosureFrame M)
    (hs : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (complexClosureMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p))) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ (3/2)
    (by norm_num) (physicalCkg_three_halves_of_monomialFrame H hH β _ M hm hs)
  linarith

#print axioms physicalLocalPauliCkg_gap_three_halves_of_monomialFrame

/-- A quadratic minimal-polynomial certificate in physical coordinates;
support is required only where the Bohr component is nonzero. -/
theorem quadraticAdjoint_active (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (l r : ℝ)
    (hA : hamiltonianCommutatorIterate H 2 A =
       ((l+r:ℝ):ℂ) • hamiltonianCommutatorIterate H 1 A - ((l*r:ℝ):ℂ) • A)
    (i : Fin D × Fin D) (hi : hermPhysicalBohrFamily H hH A i ≠ 0) :
    hermPhysicalBohrFrequencies H hH i = l ∨ hermPhysicalBohrFrequencies H hH i = r := by
  have he : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i.1 i.2 ≠ 0 := by
    intro hz
    apply hi
    simp [hermPhysicalBohrFamily,fullMatrixUnitFamily,matrixUnitBohrFamily,hz,Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
  let d : ℝ := hH.eigenvalues i.1-hH.eigenvalues i.2
  have h := hermEnergyCoordinates_commutatorIterate_entry H hH A 2 i.1 i.2
  rw [hA,hermEnergyCoordinates_sub,hermEnergyCoordinates_smul,hermEnergyCoordinates_smul,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply, smul_eq_mul,smul_eq_mul,
    hermEnergyCoordinates_commutatorIterate_entry H hH A 1 i.1 i.2,pow_one] at h
  have hh : (((l:ℂ)+r)*(d:ℂ) - l*r) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i.1 i.2 =
      (d:ℂ)^2 * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i.1 i.2 := by
    dsimp [d]
    push_cast at h ⊢
    linear_combination h
  have heq : (l+r)*d-l*r=d^2 := by exact_mod_cast mul_right_cancel₀ he hh
  have hf : (d-l)*(d-r)=0 := by linarith [show (d-l)*(d-r)=d^2-((l+r)*d-l*r) by ring]
  change d=l ∨ d=r
  simpa only [sub_eq_zero] using mul_eq_zero.mp hf

theorem physicalCkg_three_halves_of_quadraticFrame [DecidableEq Q]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Q→Operator D)
    (M : P→Q→ℂ) (hm : ComplexClosureFrame M) (l r : P→ℝ)
    (hA : ∀ p, hamiltonianCommutatorIterate H 2 (complexClosureMix M A p) =
      ((l p+r p:ℝ):ℂ) • hamiltonianCommutatorIterate H 1 (complexClosureMix M A p)
        - ((l p*r p:ℝ):ℂ) • complexClosureMix M A p) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ (3/2:ℝ)*physicalCkgPlainEnergy H hH β A X := by
  have hd : physicalCkgDampedEnergy H hH β (complexClosureMix M A) X =
      physicalCkgDampedEnergy H hH β A X := by
    unfold physicalCkgDampedEnergy
    rw [←Complex.re_sum,←Complex.re_sum]
    exact congrArg Complex.re (complexClosureGram_weighted H hH _ X M hm A _)
  have hp : physicalCkgPlainEnergy H hH β (complexClosureMix M A) X =
      physicalCkgPlainEnergy H hH β A X := by
    unfold physicalCkgPlainEnergy
    rw [←Complex.re_sum,←Complex.re_sum]
    exact congrArg Complex.re (complexClosureGram_weighted H hH _ X M hm A _)
  rw [←hd,←hp]
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => ckgSource_three_halves_of_active_pair β (l p) (r p) _ _ _
    (fun i hi => quadraticAdjoint_active H hH _ _ _ (hA p) i hi) X

/-- All physical parents use the original full matched list, and these are
their smallest strictly positive eigenvalues, not trial Rayleigh quotients. -/
theorem physicalLocalPauliCkg_gap_three_halves_of_quadraticFrame {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β) (M : P→(Fin n×Fin 3)→ℂ) (hm : ComplexClosureFrame M) (l r : P→ℝ)
    (hA : ∀ p, hamiltonianCommutatorIterate H 2 (complexClosureMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p) =
      ((l p+r p:ℝ):ℂ) • hamiltonianCommutatorIterate H 1 (complexClosureMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p)
        - ((l p*r p:ℝ):ℂ) • complexClosureMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ (3/2)
    (by norm_num) (physicalCkg_three_halves_of_quadraticFrame H hH β _ M hm l r hA)
  linarith

#print axioms physicalLocalPauliCkg_gap_three_halves_of_quadraticFrame

#print axioms physicalLocalPauliCkg_gap_three_halves_of_evenFrame
end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenAdjointClosure
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FrequencyPushforward
import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! The original automatic source and any user-specified unitary spectral
resolution of the same H have exactly equal complete CKG forms. Degenerate
energies and repeated Bohr frequencies are allowed. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]

theorem wplainForm_active_clock_congr (ν ν' : I→ℝ) (w : ℝ→ℝ→ℝ)
    (ρ : Operator D) (A : I→Operator D) (h : ∀ i, A i≠0 → ν i=ν' i) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (ν i) (ν j)) ρ A X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (ν' i) (ν' j)) ρ A X := by
  classical
  unfold Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : A i=0
  · simp [hi,Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  by_cases hj : A j=0
  · simp [hj,Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  simp only [h i hi,h j hj]

/-- No spectral basis is chosen for the alternative decomposition B;
its defining obligations are reconstruction and the actual commutator equation. -/
theorem wplainForm_hermBohr_eq_eigenDecomposition (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (B : I→Operator D) (ν : I→ℝ) (hB : ∑ i, B i=A)
    (he : ∀ i, H*B i-B i*H=(ν i : ℂ) • B i) (w : ℝ→ℝ→ℝ) (ρ X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (hermPhysicalBohrFrequencies H hH i) (hermPhysicalBohrFrequencies H hH j))
      ρ (hermPhysicalBohrFamily H hH A) X =
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (ν i) (ν j)) ρ B X := by
  classical
  let C : ((Fin D×Fin D)×I) → Operator D := fun ij => hermPhysicalBohrFamily H hH (B ij.2) ij.1
  have hf : Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket Prod.fst C = hermPhysicalBohrFamily H hH A := by
    funext i
    rw [←hB,hermPhysicalBohrFamily_sum_proposals]
    simp [Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket,C,Fintype.sum_prod_type]
  have hs : Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket Prod.snd C = B := by
    funext i
    simp [Qatlib.Concepts.GibbsSource.SourceForms.frequencyBucket,C,Fintype.sum_prod_type]
    simpa only [Fintype.sum_prod_type] using sum_hermPhysicalBohrFamily H hH (B i)
  have hact (ij : (Fin D×Fin D)×I) (hn : C ij ≠ 0) :
      hermPhysicalBohrFrequencies H hH ij.1=ν ij.2 := by
    have hn' : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (B ij.2) ij.1.1 ij.1.2 ≠ 0 := by
      intro hz; apply hn
      simp [C,hermPhysicalBohrFamily,fullMatrixUnitFamily,matrixUnitBohrFamily,hz,Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
    have h1 := hermEnergyCoordinates_commutatorIterate_entry H hH (B ij.2) 1 ij.1.1 ij.1.2
    change Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H*B ij.2-B ij.2*H) _ _ = _ at h1
    rw [he,hermEnergyCoordinates_smul,Matrix.smul_apply,smul_eq_mul,pow_one] at h1
    change hH.eigenvalues ij.1.1-hH.eigenvalues ij.1.2=ν ij.2
    exact_mod_cast (mul_right_cancel₀ hn' h1).symm
  rw [←hf,←hs,←Qatlib.Concepts.GibbsSource.SourceForms.wplainForm_pushforward,←Qatlib.Concepts.GibbsSource.SourceForms.wplainForm_pushforward]
  exact wplainForm_active_clock_congr _ _ w ρ C hact X

theorem hermGibbs_eq_fullPhysicalGibbs_of_diagonalization (H : Operator D) (hH : H.IsHermitian)
    (U : Operator D) (lam : Fin D→ℝ) (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    (β : ℝ) : hermGibbs H hH β=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalGibbs U lam β := by
  have hUU : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  have hu : IsUnit U := ⟨⟨U,Uᴴ,hUU,hU⟩,rfl⟩
  have hi : U⁻¹=Uᴴ := Matrix.inv_eq_left_inv hU
  let z : ℂ := ((-β:ℝ):ℂ)
  have hs : z • H = U * Matrix.diagonal (fun i => z*(lam i:ℂ)) * Uᴴ := by
    rw [hdiag]
    unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj
    rw [←Matrix.smul_mul,←Matrix.mul_smul]
    congr 2
    ext i j; by_cases h : i=j <;> simp [h]
  have hExp : NormedSpace.exp (z • H) =
      U*Matrix.diagonal (fun i => (Real.exp (-(β*lam i)):ℂ))*Uᴴ := by
    rw [hs,←hi,Matrix.exp_conj U _ hu,hi,exp_complex_diagonal]
    congr 1
    congr 1
    funext i
    simp only [z,←Complex.ofReal_mul,←Complex.ofReal_exp,neg_mul]
  rw [hermGibbs_eq_normalized_matrixExp]
  change (Matrix.trace (NormedSpace.exp (z • H)))⁻¹ • NormedSpace.exp (z • H) = _
  rw [hExp,Matrix.trace_mul_comm,←Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.trace_diagonal]
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalGibbs Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj
  rw [gibbsDiag_eq_normalized_exponential_diagonal,Matrix.mul_smul,Matrix.smul_mul,Complex.ofReal_sum]

/-- Universal weight, including both actual plain and actual damped kernels. -/
theorem chosenSpectral_wplain [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (U : Operator D) (lam : Fin D→ℝ) (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    (β : ℝ) (w : ℝ→ℝ→ℝ) (A X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (hermPhysicalBohrFrequencies H hH i) (hermPhysicalBohrFrequencies H hH j))
      (hermGibbs H hH β) (hermPhysicalBohrFamily H hH A) X =
    Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => w (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam i) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam j)) (gibbsDiag lam β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U A)) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X) := by
  rw [wplainForm_hermBohr_eq_eigenDecomposition H hH A (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition U A) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition_sum U A hU) (fun i => hdiag ▸ Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition_bohr U A lam hU i)]
  rw [hermGibbs_eq_fullPhysicalGibbs_of_diagonalization H hH U lam hU hdiag]
  conv_lhs => arg 4; rw [← Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse U X hU]
  exact wplainForm_unitary_conj U _ _ _ _ hU (gibbsDiag_nonneg lam β)
    (fourthRoot_gibbsDiag_isUnit lam β (0:Fin D))

private theorem chosen_dampedWeight (β : ℝ) (rho : Operator D) (ν : I→ℝ) (A : I→Operator D) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β rho ν A X =
      Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun i j => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν i) (ν j)*Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν i-ν j))) rho A X := by
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]

/-- Sparse mixed proposals need only occur in some diagonalizing unitary,
not in the representative chosen by the spectral theorem implementation. -/
theorem physicalCkg_three_halves_of_chosenMonomialFrame [NeZero D] [DecidableEq Q]
    (H : Operator D) (hH : H.IsHermitian) (U : Operator D) (lam : Fin D→ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    (β : ℝ) (A : Q→Operator D) (M : P→Q→ℂ) (hm : ComplexClosureFrame M)
    (hs : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix M A p)))
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤ (3/2:ℝ)*physicalCkgPlainEnergy H hH β A X := by
  rw [←physicalCkgDampedEnergy_complexClosureMix H hH β M hm A,
    ←physicalCkgPlainEnergy_complexClosureMix H hH β M hm A]
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have le := Qatlib.Concepts.GibbsSource.SourceForms.fullMonomial_sourceDomination lam β _ (hs p) (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ X)
  rw [chosen_dampedWeight] at le ⊢
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm at le ⊢
  have hg := chosenSpectral_wplain H hH U lam hU hdiag β
    (fun a b => 2*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β a b * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (a-b))) (complexClosureMix M A p) X
  have hp := chosenSpectral_wplain H hH U lam hU hdiag β (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β) (complexClosureMix M A p) X
  rw [hg,hp]
  exact le

theorem physicalLocalPauliCkg_gap_three_halves_of_chosenMonomialFrame {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (U : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)→ℝ)
    (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam) {β : ℝ} (hβ : 0<β)
    (M : P→(Fin n×Fin 3)→ℂ) (hm : ComplexClosureFrame M)
    (hs : ∀ p, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (complexClosureMix M (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) p))) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (3/2:ℝ)*physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  have h := physicalLocalPauliCkgPositiveGap_comparison hn H hH hβ (3/2)
    (by norm_num) (physicalCkg_three_halves_of_chosenMonomialFrame H hH U lam hU hdiag β _ M hm hs)
  linarith

#print axioms physicalLocalPauliCkg_gap_three_halves_of_chosenMonomialFrame

#print axioms chosenSpectral_wplain
end QuantumAlgorithmResearch.GibbsParentHamiltonian

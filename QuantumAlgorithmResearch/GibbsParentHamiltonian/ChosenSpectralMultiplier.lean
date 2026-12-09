import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralFrame
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullUnitaryTransport
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! Alternative spectral coordinates for the original *operator-valued*
Bohr multiplier. This applies to one proposal, before taking its Gram. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {I : Type*} [Fintype I]

theorem physicalBohrSum_eq_eigenDecomposition (H : Operator D) (hH : H.IsHermitian)
    (A : Operator D) (B : I→Operator D) (ν : I→ℝ) (hB : ∑ i, B i=A)
    (he : ∀ i, H*B i-B i*H=(ν i : ℂ) • B i) (f : ℝ→ℂ) :
    (∑ a, f (hermPhysicalBohrFrequencies H hH a) • hermPhysicalBohrFamily H hH A a) =
    ∑ i, f (ν i) • B i := by
  classical
  calc
    _ = ∑ i, ∑ a, f (hermPhysicalBohrFrequencies H hH a) • hermPhysicalBohrFamily H hH (B i) a := by
      conv_lhs => rw [←hB]
      simp_rw [hermPhysicalBohrFamily_sum_proposals,Finset.smul_sum]
      exact Finset.sum_comm
    _ = ∑ i, ∑ a, f (ν i) • hermPhysicalBohrFamily H hH (B i) a := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases hz : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (B i) a.1 a.2=0
      · simp [hermPhysicalBohrFamily,fullMatrixUnitFamily,matrixUnitBohrFamily,hz,Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates]
      have h1 := hermEnergyCoordinates_commutatorIterate_entry H hH (B i) 1 a.1 a.2
      change Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (H*B i-B i*H) _ _ = _ at h1
      rw [he,hermEnergyCoordinates_smul,Matrix.smul_apply,smul_eq_mul,pow_one] at h1
      have hf : hermPhysicalBohrFrequencies H hH a = ν i := by
        change hH.eigenvalues a.1-hH.eigenvalues a.2=ν i
        exact_mod_cast (mul_right_cancel₀ hz h1).symm
      rw [hf]
    _ = _ := by simp only [← Finset.smul_sum,sum_hermPhysicalBohrFamily]

theorem chosenSpectral_bohrMultiplier (H : Operator D) (hH : H.IsHermitian)
    (U : Operator D) (lam : Fin D→ℝ) (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    (f : ℝ→ℂ) (A : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U
      (∑ a, f (hermPhysicalBohrFrequencies H hH a) • hermPhysicalBohrFamily H hH A a) =
    bohrMultiplier lam f (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U A) := by
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_injective U hU
  change Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj U (Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj Uᴴ _) = _
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj_inverse U _ hU,
    physicalBohrSum_eq_eigenDecomposition H hH A (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition U A) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition_sum U A hU) (fun i => hdiag ▸ Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition_bohr U A lam hU i)]
  have he : ∀ A : Operator D, fullMatrixUnitFamily A = Qatlib.Concepts.GibbsSource.SourceForms.fullTransition A := by
    intro E;funext a;exact smul_matUnit_one a.1 a.2 _
  rw [bohrMultiplier_eq_sum,he]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalTransition,Qatlib.Concepts.GibbsSource.SourceForms.fullUnitaryConj,Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu]

/-- The actual single Gaussian-filtered proposal, including zero/repeated
frequencies in any supplied diagonalizing unitary of the same H. -/
theorem chosenSpectral_physicalFilteredProposal (H : Operator D) (hH : H.IsHermitian)
    (U : Operator D) (lam : Fin D→ℝ) (hU : Uᴴ*U=1) (hdiag : H=Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian U lam)
    (β : ℝ) (A : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U (physicalFilteredProposal H hH β A) =
    bohrMultiplier lam (fun v => (dllGaussianFilter β v:ℂ)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal U A) := by
  unfold physicalFilteredProposal filteredBohrSum
  exact chosenSpectral_bohrMultiplier H hH U lam hU hdiag (fun v => (dllGaussianFilter β v:ℂ)) A

#print axioms chosenSpectral_physicalFilteredProposal
end QuantumAlgorithmResearch.GibbsParentHamiltonian

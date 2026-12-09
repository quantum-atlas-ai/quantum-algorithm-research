import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredGaussian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Gaussian filtering preserves a proved complete-family local gradient bound

This lemma transports a bound for an arbitrary entire proposal family through
its actual Gaussian filter. The reference gradient is the original complete
local Pauli gradient in the same Gibbs state. The family estimate is an
explicit intermediate input, not an assumed physical parent comparison.
-/
open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem physicalFilteredProposal_add_linear (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A B : Operator D) :
    physicalFilteredProposal H hH β (A+B) =
      physicalFilteredProposal H hH β A + physicalFilteredProposal H hH β B := by
  have hinj : Function.Injective (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH) := by
    intro X Y h
    have h' := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH) h
    simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] using h'
  apply hinj
  have hadd (X Y : Operator D) : Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (X+Y) =
      Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X + Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y := by
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates, Matrix.mul_add, Matrix.add_mul]
  rw [hadd, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_physicalFilteredProposal, hermEnergyCoordinates_physicalFilteredProposal,
    hadd]
  ext i j
  simp only [bohrMultiplier, Matrix.add_apply, mul_add]

theorem physicalFilteredProposal_sub_linear (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A B : Operator D) :
    physicalFilteredProposal H hH β (A-B) =
      physicalFilteredProposal H hH β A - physicalFilteredProposal H hH β B := by
  have hinj : Function.Injective (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH) := by
    intro X Y h
    have h' := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH) h
    simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] using h'
  apply hinj
  rw [hermEnergyCoordinates_sub, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_physicalFilteredProposal, hermEnergyCoordinates_physicalFilteredProposal,
    hermEnergyCoordinates_sub]
  ext i j
  simp only [bohrMultiplier, Matrix.sub_apply, mul_sub]

variable {n : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]

/-- An actual collective family bound survives the original beta²/4 Gaussian
filter, paying only a proved scalar moment and the local propagation rate. -/
theorem kmsCommutatorVector_filteredFamily_le_localGradient
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (A : P → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (C : ℝ) (hC : 0 ≤ C)
    (hfamily : ∀ Z : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) A Z‖ ≤
        C * ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (A p)) Y‖ ≤
      C * (2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let G := ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖
  let V := fun t : ℝ => kmsCommutatorVector ρ
    (fun p => physicalRealTimeEvolution H hH t (A p)) Y
  have hV : Integrable V (dllProposalMeasure β) :=
    kmsCommutatorVector_physicalTime_integrable H hH β A Y
  have hdom : Integrable (fun t : ℝ => C * Real.exp (κ * |t|) * G) (dllProposalMeasure β) :=
    ((dllProposal_exp_abs_integrable β κ).const_mul C).mul_const G
  have hbound (t : ℝ) : ‖V t‖ ≤ C * Real.exp (κ * |t|) * G := by
    dsimp only [V]
    rw [kmsCommutatorVector_norm_evolved_family]
    have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hrad Y (-t)
    change ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (physicalRealTimeEvolution H hH (-t) Y)‖ ≤
      Real.exp (κ * |-t|) * G at hg
    rw [abs_neg] at hg
    exact (hfamily (physicalRealTimeEvolution H hH (-t) Y)).trans
      ((mul_le_mul_of_nonneg_left hg hC).trans_eq (by ring))
  rw [kmsCommutatorVector_physicalFilteredProposal_integral]
  change ‖∫ t, V t ∂dllProposalMeasure β‖ ≤ _
  calc
    _ ≤ ∫ t, ‖V t‖ ∂dllProposalMeasure β := norm_integral_le_integral_norm _
    _ ≤ ∫ t, C * Real.exp (κ * |t|) * G ∂dllProposalMeasure β :=
      integral_mono hV.norm hdom hbound
    _ = C * (∫ t, Real.exp (κ * |t|) ∂dllProposalMeasure β) * G := by
      rw [integral_mul_const, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_dllProposal_exp_abs_le β κ) hC) (norm_nonneg _)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

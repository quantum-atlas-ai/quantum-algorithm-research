module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The actual Gaussian proposal as a real-time matrix integral

The proposal measure has variance `beta^2 / 4`. It differs from the
variance `beta^2 / 8` measure used to average DLL parent forms into CKG.
The Bochner integral below is on the original complete matrix space and
uses the same actual H, spectral basis and proposal as `physicalFilteredProposal`.
It is valid at beta = 0 and for repeated eigenvalues.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

/-- The actual proposal-filter measure, of variance `beta^2 / 4`. -/
noncomputable def dllProposalMeasure (β : ℝ) : Measure ℝ :=
  gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity))

instance dllProposalMeasure_isProbabilityMeasure (β : ℝ) :
    IsProbabilityMeasure (dllProposalMeasure β) := by
  unfold dllProposalMeasure
  infer_instance

theorem dllProposal_bohrPhase_integrable (β ν : ℝ) :
    Integrable (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν) (dllProposalMeasure β) := by
  apply Integrable.of_bound (C := 1)
  · have h : Continuous (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν) := by unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase; fun_prop
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      (Complex.norm_exp_ofReal_mul_I (ν * t)).le

/-- The Fourier coefficient is the existing DLL filter, including at beta = 0. -/
theorem integral_dllProposal_bohrPhase (β ν : ℝ) :
    ∫ t, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t ∂dllProposalMeasure β = (dllGaussianFilter β ν : ℂ) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.ofReal_mul]
  rw [← charFun_apply_real, dllProposalMeasure, charFun_gaussianReal,
    dllGaussianFilter, Complex.ofReal_exp]
  congr 1
  change (ν : ℂ) * 0 * Complex.I - ((β ^ 2 / 4 : ℝ) : ℂ) * (ν : ℂ) ^ 2 / 2 =
    ((-(β ^ 2 * ν ^ 2) / 8 : ℝ) : ℂ)
  push_cast
  ring

variable {D : ℕ}

@[reducible] private noncomputable def gaussianProposalContinuousENorm : ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))

attribute [local instance] gaussianProposalContinuousENorm

/-- An arbitrary scalar spectral multiplier in the complete energy basis. -/
noncomputable def bohrMultiplier (lam : Fin D → ℝ) (f : ℝ → ℂ)
    (A : Operator D) : Operator D :=
  fun i j => f (lam i - lam j) * A i j

theorem bohrMultiplier_eq_sum (lam : Fin D → ℝ) (f : ℝ → ℂ)
    (A : Operator D) :
    bohrMultiplier lam f A =
      ∑ a : Fin D × Fin D, f (lam a.1 - lam a.2) • fullMatrixUnitFamily A a := by
  classical
  ext i j
  simp only [bohrMultiplier, fullMatrixUnitFamily, matrixUnitBohrFamily,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
    Fintype.sum_prod_type]
  simp [ite_and]

theorem hermPhysicalCoordinates_sum {ι : Type*} [Fintype ι]
    (H : Operator D) (hH : H.IsHermitian) (A : ι → Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (∑ a, A a) =
      ∑ a, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH (A a) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates, Matrix.mul_sum, Finset.sum_mul]

/-- The complete physical time orbit, without discarding zero or repeated frequencies. -/
theorem physicalRealTimeEvolution_eq_bohrSum
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A : Operator D) :
    physicalRealTimeEvolution H hH t A =
      ∑ a : Fin D × Fin D,
        Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) t •
          hermPhysicalBohrFamily H hH A a := by
  change Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
    (bohrMultiplier hH.eigenvalues (fun ν => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t)
      (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) = _
  rw [bohrMultiplier_eq_sum, hermPhysicalCoordinates_sum]
  simp only [hermPhysicalCoordinates_smul, hermPhysicalBohrFamily,
    hermPhysicalBohrFrequencies, matrixUnitBohrFrequencies]

/-- Integrability of the full physical matrix-valued time orbit. -/
theorem physicalRealTimeEvolution_dllProposal_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Integrable (ε := Fin D → Fin D → ℂ) (fun t => physicalRealTimeEvolution H hH t A)
      (dllProposalMeasure β) := by
  classical
  let f : (Fin D × Fin D) → ℝ → (Fin D → Fin D → ℂ) := fun a t =>
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hermPhysicalBohrFrequencies H hH a) t • hermPhysicalBohrFamily H hH A a
  have hi (a : Fin D × Fin D) : Integrable (f a) (dllProposalMeasure β) := by
    exact (dllProposal_bohrPhase_integrable β (hermPhysicalBohrFrequencies H hH a)).smul_const
      (hermPhysicalBohrFamily H hH A a : Fin D → Fin D → ℂ)
  have hs (s : Finset (Fin D × Fin D)) :
      Integrable (fun t : ℝ => s.sum (fun a => f a t)) (dllProposalMeasure β) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using!
        (integrable_zero _ _ _ : Integrable (fun _ : ℝ => (0 : Fin D → Fin D → ℂ))
          (dllProposalMeasure β))
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using! (hi a).add ih
  exact (hs Finset.univ).congr (Filter.Eventually.of_forall fun t => by
    exact (physicalRealTimeEvolution_eq_bohrSum H hH t A).symm)

/-- The existing filtered physical proposal is the actual Bochner matrix integral. -/
theorem physicalFilteredProposal_eq_gaussianIntegral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A =
      ∫ t, physicalRealTimeEvolution H hH t A ∂dllProposalMeasure β := by
  classical
  simp_rw [physicalRealTimeEvolution_eq_bohrSum]
  rw [integral_finsetSum _ fun a _ =>
    (dllProposal_bohrPhase_integrable β (hermPhysicalBohrFrequencies H hH a)).smul_const
      (hermPhysicalBohrFamily H hH A a)]
  simp_rw [integral_smul_const, integral_dllProposal_bohrPhase]
  rfl

/-- The integrand is conjugation by the actual power-series matrix exponential. -/
theorem physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A =
      ∫ t, NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)
        ∂dllProposalMeasure β := by
  rw [physicalFilteredProposal_eq_gaussianIntegral]
  simp_rw [physicalRealTimeEvolution_eq_matrixExp_conj]

/-- The same operator in the energy basis is a pointwise Gaussian multiplier. -/
theorem physicalFilteredProposal_eq_spectralMultiplier
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A =
      Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
        (bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
          (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A)) := by
  rw [bohrMultiplier_eq_sum, hermPhysicalCoordinates_sum]
  simp only [physicalFilteredProposal, filteredBohrSum,
    hermPhysicalCoordinates_smul, hermPhysicalBohrFamily,
    hermPhysicalBohrFrequencies, matrixUnitBohrFrequencies]

theorem hermEnergyCoordinates_physicalFilteredProposal
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (physicalFilteredProposal H hH β A) =
      bohrMultiplier hH.eigenvalues (fun ν => (dllGaussianFilter β ν : ℂ))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A) := by
  rw [physicalFilteredProposal_eq_spectralMultiplier, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse]

/-- The zero-variance endpoint is exactly the original unfiltered proposal. -/
theorem physicalFilteredProposal_zero
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    physicalFilteredProposal H hH 0 A = A := by
  simpa [physicalFilteredProposal, filteredBohrSum, dllGaussianFilter] using
    sum_hermPhysicalBohrFamily H hH A

/-- Gaussian proposal filtering commutes with the same Hamiltonian's real-time flow. -/
theorem physicalFilteredProposal_physicalRealTimeEvolution
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β (physicalRealTimeEvolution H hH t A) =
      physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β A) := by
  rw [physicalFilteredProposal_eq_spectralMultiplier,
    hermEnergyCoordinates_physicalRealTimeEvolution]
  unfold physicalRealTimeEvolution
  rw [hermEnergyCoordinates_physicalFilteredProposal]
  congr 1
  ext i j
  change (dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
      (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j) =
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hH.eigenvalues i - hH.eigenvalues j) t *
      ((dllGaussianFilter β (hH.eigenvalues i - hH.eigenvalues j) : ℂ) *
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH A i j)
  ring

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

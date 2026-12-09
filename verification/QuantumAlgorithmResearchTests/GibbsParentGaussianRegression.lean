import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianIncidentFilter
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingIncidentSum
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators Matrix.Norms.Elementwise

set_option autoImplicit false

noncomputable section

@[reducible] private noncomputable def gaussianRegressionContinuousENorm (D : ℕ) :
    ContinuousENorm (Operator D) :=
  inferInstanceAs (ContinuousENorm (Fin D → Fin D → ℂ))

attribute [local instance] gaussianRegressionContinuousENorm

/- Literal consumers of the actual proposal measure, physical source, weighted
estimates and commuting incident model. The ambient elementwise norm is used
only to construct the finite-dimensional Bochner integral; every weighted
inequality below uses the existing same-H KMS norm. -/

example (β : ℝ) :
    dllProposalMeasure β = gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity)) := rfl

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    Integrable (fun t => physicalRealTimeEvolution H hH t A)
      (gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity))) :=
  physicalRealTimeEvolution_dllProposal_integrable H hH β A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β A =
      ∫ t, NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)
        ∂(gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity))) :=
  physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral H hH β A

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) :
    physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) =
      ∫ t, NormedSpace.exp (((t : ℂ) * Complex.I) • H) *
        Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)
        ∂(gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity))) :=
  physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral H hH β _

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A) ≤
      kmsNorm (hermGibbs H hH β) A :=
  physicalFilteredProposal_kmsNorm_le H hH β A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalRealTimeEvolution H hH t A - A) ≤
      |t| * kmsNorm (hermGibbs H hH β) (H * A - A * H) :=
  physicalRealTimeEvolution_sub_kmsNorm_le H hH β t A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A - A) ≤
      Real.sqrt (β ^ 2 / 8) * kmsNorm (hermGibbs H hH β) (H * A - A * H) :=
  physicalFilteredProposal_sub_kmsNorm_le_commutator H hH β A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalFilteredProposal H hH β A - A) ≤
      (β ^ 2 / 8) * kmsNorm (hermGibbs H hH β)
        (H * (H * A - A * H) - (H * A - A * H) * H) :=
  physicalFilteredProposal_sub_kmsNorm_le_double_commutator H hH β A

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) :
    kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      (β ^ 2 / 8) * kmsNorm (hermGibbs H hH β)
        (H * (H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H) -
          (H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H) * H) :=
  physicalFilteredProposal_sub_kmsNorm_le_double_commutator H hH β _

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (A : Operator D) :
    physicalFilteredProposal H hH 0 A = A :=
  physicalFilteredProposal_zero H hH A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : Operator D) :
    physicalFilteredProposal H hH β (physicalRealTimeEvolution H hH t A) =
      physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β A) :=
  physicalFilteredProposal_physicalRealTimeEvolution H hH β t A

-- The following three literal formulations were supplied independently
-- of the Gaussian implementations.

example {D : ℕ} (P K : Operator D) (hK : K.IsHermitian) (β c : ℝ) :
    (∫ t, P * NormedSpace.exp ((((c * t : ℝ) : ℂ) * Complex.I) • K)
      ∂(gaussianReal 0 (NNReal.mk (β ^ 2 / 4) (by positivity)))) =
      P * NormedSpace.exp (((-(β ^ 2 * c ^ 2) / 8 : ℝ) : ℂ) • (K * K)) :=
  integral_gaussian_matrixExp_left P K hK β c

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P =
      P * NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
        (((1 / 2 : ℂ) • (H - P * H * P)) *
          ((1 / 2 : ℂ) • (H - P * H * P)))) :=
  physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) (B : ι → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hHsum : H = ∑ i, B i) (S : Finset ι)
    (hpair : ∀ i j, Commute (B i) (B j))
    (hflip : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * B i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if i ∈ S then -(B i) else B i) :
    physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
        ((∑ i ∈ S, B i) * (∑ i ∈ S, B i))) := by
  have hc : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
    rw [hHsum]
    exact commute_sum_conjugate_of_pairwise_conjugation_signs _ B S hpair hflip
  have hi : incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) = ∑ i ∈ S, B i := by
    rw [hHsum]
    exact incidentHamiltonian_sum_of_conjugation_signs _ B S hflip
  rw [physicalFilteredLocalPauli_eq_incidentGaussian n H hH β p hc, hi]

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) =
      Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
        NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
          (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) *
            incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))) := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, physicalFilteredProposal_smul,
    physicalFilteredLocalPauli_eq_incidentGaussian n H hH β p hcomm]

#print axioms physicalFilteredProposal_eq_gaussianMatrixExponentialIntegral
#print axioms physicalFilteredProposal_sub_kmsNorm_le_double_commutator
#print axioms integral_gaussian_matrixExp_left
#print axioms physicalFilteredProposal_involution_eq_incidentGaussian

end

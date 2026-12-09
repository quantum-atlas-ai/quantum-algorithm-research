module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentGaussianCoercivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# Gaussian recovery for the original complete physical Pauli family

The physical proposal scale is retained. The final energy inequality uses
the exact original 1/(6n), including both proposal normalization and the
plain time measure's mass 1/2. All three axes and all n sites occur in the
finite sum. This is coercivity of the filtered plain gradient, not the
still separate all-time parent comparison.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

open scoped Matrix.Norms.Frobenius in
theorem kmsNorm_smul_source (ρ X : Operator D) (z : ℂ) :
    kmsNorm ρ (z • X) = ‖z‖ * kmsNorm ρ X := by
  simp only [kmsNorm_eq_sourceHSNorm, thermalSandwich, Matrix.mul_smul, Matrix.smul_mul,
    sourceHSNorm_eq_frobenius, norm_smul]

/-- The unaltered normalized physical proposal inherits exactly the same recovery coefficient. -/
theorem kmsNorm_normalizedLocalPauli_commutator_le_physicalFilteredProposal
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (K : ℝ) (hK : ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) ≤
      incidentGaussianRecoveryConstant β K * kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) * Y -
          Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, physicalFilteredProposal_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNorm_smul_source]
  have h := mul_le_mul_of_nonneg_left
    (kmsNorm_localPauli_commutator_le_physicalFilteredProposal n H hH β p hcomm K hK Y)
    (norm_nonneg (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n))
  simpa only [mul_left_comm (‖Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n‖) (incidentGaussianRecoveryConstant β K)]
    using h

theorem kmsNorm_sq_eq_kmsInner_re_source (ρ X : Operator D) :
    kmsNorm ρ X ^ 2 = (kmsInner ρ X X).re := by
  exact Real.sq_sqrt (kmsInner_re_self_nonneg ρ X)

/-- Every original physical Pauli label is included; no proposal subset is substituted. -/
theorem physicalPauli_bareGradient_le_filteredGradient
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      (kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
      incidentGaussianRecoveryConstant β K ^ 2 * physicalPauliFilteredGradient n H hH β Y := by
  unfold physicalPauliFilteredGradient
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [← kmsNorm_sq_eq_kmsInner_re_source, ← kmsNorm_sq_eq_kmsInner_re_source]
  have h := kmsNorm_localPauli_commutator_le_physicalFilteredProposal
    n H hH β p (hcomm p) K (hK p) Y
  have hC : 0 ≤ incidentGaussianRecoveryConstant β K := by
    unfold incidentGaussianRecoveryConstant
    positivity
  have ha : 0 ≤ kmsNorm (hermGibbs H hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := Real.sqrt_nonneg _
  have hb : 0 ≤ incidentGaussianRecoveryConstant β K *
      kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :=
    mul_nonneg hC (Real.sqrt_nonneg _)
  have hs := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb ha)
  nlinarith

/-- Actual normalized plain-parent coercivity with its exact half-mass coefficient. -/
theorem physicalDllPlainEnergy_ge_bareGradient
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) * (∑ p : Fin n × Fin 3,
      (kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
      incidentGaussianRecoveryConstant β K ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) := by
  rw [physicalDllPlainEnergy_eq_filteredGradient hn]
  have h := mul_le_mul_of_nonneg_left
    (physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y)
    (by positivity : 0 ≤ 1 / (6 * (n : ℝ)))
  simpa only [mul_left_comm (1 / (6 * (n : ℝ)))
    (incidentGaussianRecoveryConstant β K ^ 2)] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian

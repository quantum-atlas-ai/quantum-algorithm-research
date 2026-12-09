module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Adjustable full-time bounds for the complete physical DLL source

The exact same-H norm estimate is kept until an explicit positive Young
parameter is chosen. Every original Pauli label is retained. This replaces
the fixed constants 2 and 8 by 1+eta and 4(1+1/eta), respectively. Integrating
the physical time measure and choosing eta remain separate operations.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem sq_le_young_of_nonneg_le (η : ℝ) (hη : 0 < η)
    (x a b : ℝ) (hx : 0 ≤ x) (hxab : x ≤ a + b) :
    x ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by
  have hs := mul_self_le_mul_self hx hxab
  have hη0 : η ≠ 0 := ne_of_gt hη
  have heq : (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 =
      (a + b) ^ 2 + (η * a - b) ^ 2 / η := by
    field_simp
    ring
  rw [heq]
  have hsq : x ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [hs]
  exact hsq.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hη.le))

/-- Adjustable propagation for all original three-axis labels before incidence. -/
theorem physicalPauliFilteredGradient_time_le_incident_young
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K η : ℝ) (hη : 0 < η)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) ≤
      (1 + η) * physicalPauliFilteredGradient n H hH β Y +
      (4 * (1 + 1 / η) * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 := by
  unfold physicalPauliFilteredGradient
  simp_rw [← kmsNorm_sq_eq_kmsInner_re_source, kmsNorm_commutator_evolved_input]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  have h := kmsNorm_timeFilteredProposal_commutator_le H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p)
    (hcomm p) K (hK p) t Y
  have hs := sq_le_young_of_nonneg_le η hη _ _ _
    (show 0 ≤ kmsNorm (hermGibbs H hH β)
      (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) * Y -
        Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))
      from Real.sqrt_nonneg _) h
  simp only [mul_pow, sq_abs] at hs
  nlinarith only [hs]

private theorem timeGradient_young_scalar_combination
    {G Gt B I C M L t η : ℝ} (hη : 0 < η)
    (ht : Gt ≤ (1 + η) * G + (4 * (1 + 1 / η) * M ^ 2 * t ^ 2) * I)
    (hi : I ≤ L * B) (hb : B ≤ C ^ 2 * G) (hL : 0 ≤ L) :
    Gt ≤ (1 + η + 4 * (1 + 1 / η) * M ^ 2 * t ^ 2 * L * C ^ 2) * G := by
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hb hL)
  calc
    _ ≤ (1 + η) * G +
        (4 * (1 + 1 / η) * M ^ 2 * t ^ 2) * (L * (C ^ 2 * G)) :=
      ht.trans (add_le_add (le_refl ((1 + η) * G))
        (mul_le_mul_of_nonneg_left hi'
          (by positivity : (0 : ℝ) ≤ 4 * (1 + 1 / η) * M ^ 2 * t ^ 2)))
    _ = _ := by ring

/-- The full original gradient estimate keeps the Young parameter available for optimization. -/
theorem physicalPauliFilteredGradient_time_le_young_of_incidence
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) ≤
      (1 + η + 4 * (1 + 1 / η) * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalPauliFilteredGradient n H hH β Y := by
  apply timeGradient_young_scalar_combination hη
    (physicalPauliFilteredGradient_time_le_incident_young n H hH β K η hη hcomm hK t Y)
    (hinc Y) _ hL
  simpa only [kmsNorm_sq_eq_kmsInner_re_source] using
    physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y

/-- All physical inputs, all original proposals, and the same exact 1/(6n) normalization. -/
theorem physicalDllTimePlainEnergy_le_young_of_incidence
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (1 + η + 4 * (1 + 1 / η) * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he := physicalDllPlainEnergy_eq_filteredGradient hn H hH β
    (thermalUnSandwich (hermGibbs H hH β) X)
  rw [thermalSandwich_thermalUnSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)] at he
  rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn, he]
  have h := mul_le_mul_of_nonneg_left
    (physicalPauliFilteredGradient_time_le_young_of_incidence n H hH β K L η hL hη hcomm hK hinc t
      (thermalUnSandwich (hermGibbs H hH β) X))
    (by positivity : 0 ≤ 1 / (6 * (n : ℝ)))
  simpa only [mul_left_comm (1 / (6 * (n : ℝ)))] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian

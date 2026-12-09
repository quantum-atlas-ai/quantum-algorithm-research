module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliCoercivity
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechTimeSource
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Full-time control from the actual incident Hamiltonian

The original Gaussian proposal evolves as Q times a unitary function of
its incident Hamiltonian. Both the multiplier and the commutator bound
use the Gibbs state of the same total Hamiltonian. No filter derivative,
spectral separation, common eigenbasis, or extensive norm of H is used.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

def incidentTimeUnitary (H P : Operator D) (t : ℝ) : Operator D :=
  NormedSpace.exp ((((-2 * t : ℝ) : ℂ) * Complex.I) • incidentHamiltonian H P)

theorem incidentTimeUnitary_eq_functionalCalculus
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) :
    incidentTimeUnitary H P t =
      hermFunctionalCalculus (incidentHamiltonian H P)
        (incidentHamiltonian_isHermitian H P hH hP) (fun x => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (-2 * x) t) := by
  rw [incidentTimeUnitary, ← hermFunctionalCalculus_complex_exp _
    (incidentHamiltonian_isHermitian H P hH hP)]
  congr 1
  funext x
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  congr 1
  push_cast
  ring

theorem incidentTimeUnitary_commute_hamiltonian
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (t : ℝ) :
    Commute (incidentTimeUnitary H P t) H := by
  rw [incidentTimeUnitary_eq_functionalCalculus H hH P hP t]
  exact (commute_hermFunctionalCalculus_of_commute _
    (incidentHamiltonian_isHermitian H P hH hP) H
    (incidentHamiltonian_commute_hamiltonian H P hcomm).symm _).symm

theorem opNorm_incidentTimeUnitary_le_one [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) : ‖incidentTimeUnitary H P t‖ ≤ 1 := by
  rw [incidentTimeUnitary_eq_functionalCalculus H hH P hP t,
    hermFunctionalCalculus, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates,
    opNorm_unitary_conj _ _ (hermUnitary_star_mul _ _), Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [norm_bohrPhase, le_refl]

theorem kmsNorm_incidentTimeUnitary_commutator_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (incidentTimeUnitary H P t * Y - Y * incidentTimeUnitary H P t) ≤
      (2 * |t|) * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) := by
  rw [incidentTimeUnitary_eq_functionalCalculus H hH P hP t]
  apply kmsNorm_hermGibbs_scalar_lipschitz_commutator H hH β _
    (incidentHamiltonian_isHermitian H P hH hP)
    (incidentHamiltonian_commute_hamiltonian H P hcomm) _ (2 * |t|) (by positivity)
  intro i j
  have h := norm_bohrPhase_sub_le
    (-2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues i)
    (-2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j) t
  refine h.trans_eq ?_
  rw [show -2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues i -
      -2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j =
      -2 * ((incidentHamiltonian_isHermitian H P hH hP).eigenvalues i -
        (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j) by ring, abs_mul]
  norm_num
  ring

/-- Exact same-H evolution of the complete filtered proposal. -/
theorem physicalRealTimeEvolution_filtered_involution
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (t : ℝ) :
    physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) =
      physicalFilteredProposal H hH β P * incidentTimeUnitary H P t := by
  let F := NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
    (incidentHamiltonian H P * incidentHamiltonian H P))
  have hFH : Commute F H :=
    commute_incidentSquare_real_exp_hamiltonian H hH P hP hcomm _
  have hFe : Commute F
      (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H)) :=
    (hFH.smul_right _).exp_right
  have hFT : Commute F (incidentHamiltonian H P) := by
    have hc : Commute (incidentHamiltonian H P * incidentHamiltonian H P)
        (incidentHamiltonian H P) := by
      change (_ * _) * _ = _ * (_ * _)
      exact Matrix.mul_assoc _ _ _
    exact (hc.smul_left _).exp_left
  have hFV : Commute F (incidentTimeUnitary H P t) :=
    (hFT.smul_right _).exp_right
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm]
  change physicalRealTimeEvolution H hH t (P * F) = (P * F) * _
  calc
    _ = physicalRealTimeEvolution H hH t P * F := by
      simp only [physicalRealTimeEvolution_eq_matrixExp_conj, Matrix.mul_assoc]
      rw [hFe.eq]
    _ = (P * incidentTimeUnitary H P t) * F := by
      rw [physicalRealTimeEvolution_involution_eq_incidentExp H hH P hPP hcomm]
      rfl
    _ = (P * F) * incidentTimeUnitary H P t := by
      rw [Matrix.mul_assoc, ← hFV.eq, ← Matrix.mul_assoc]

/-- Only the local incident commutator controls time growth. -/
theorem kmsNorm_timeFilteredProposal_commutator_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P)) ≤
      kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) +
      2 * Real.exp (|β| * K / 2) * |t| *
        kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) := by
  rw [physicalRealTimeEvolution_filtered_involution H hH β P hP hPP hcomm t]
  have h := kmsNorm_product_commutator_le (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    (physicalFilteredProposal H hH β P) (incidentTimeUnitary H P t) Y
  rw [flat_hermGibbs_eq_of_commute H hH β _
    (incidentTimeUnitary_commute_hamiltonian H hH P hP hcomm t)] at h
  apply h.trans
  have hleft := mul_le_mul
    (norm_sharp_physicalFilteredProposal_le_incident H hH β P hP hPP hcomm K hK)
    (kmsNorm_incidentTimeUnitary_commutator_le H hH β P hP hcomm t Y)
    (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hright := mul_le_mul_of_nonneg_right
    (opNorm_incidentTimeUnitary_le_one H hH P hP t)
    (show 0 ≤ kmsNorm (hermGibbs H hH β)
      (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P)
      from Real.sqrt_nonneg _)
  have hs := add_le_add hleft hright
  simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm, add_comm] using hs

theorem bohrEvolution_mul_source (lam : Fin D → ℝ) (t : ℝ)
    (A B : Operator D) :
    bohrEvolution lam t (A * B) = bohrEvolution lam t A * bohrEvolution lam t B := by
  let U := Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i) t)
  let V := Matrix.diagonal (fun i => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i) (-t))
  have hVU : V * U = 1 := by
    ext i j
    simp only [V, U, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_comm, bohrPhase_mul_neg_time, sub_self, bohrPhase_zero_frequency]
    · simp [hij]
  simp only [bohrEvolution_eq_diagonal_conj]
  change U * (A * B) * V = (U * A * V) * (U * B * V)
  symm
  calc
    _ = U * A * (V * U) * B * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem physicalRealTimeEvolution_mul_source
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A B : Operator D) :
    physicalRealTimeEvolution H hH t (A * B) =
      physicalRealTimeEvolution H hH t A * physicalRealTimeEvolution H hH t B := by
  apply hermEnergyCoordinates_injective H hH
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul, hermEnergyCoordinates_physicalRealTimeEvolution,
    bohrEvolution_mul_source]

theorem physicalRealTimeEvolution_sub_source
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (A B : Operator D) :
    physicalRealTimeEvolution H hH t (A - B) =
      physicalRealTimeEvolution H hH t A - physicalRealTimeEvolution H hH t B := by
  apply hermEnergyCoordinates_injective H hH
  simp only [hermEnergyCoordinates_sub, hermEnergyCoordinates_physicalRealTimeEvolution]
  ext i j
  simp [bohrEvolution, mul_sub]

theorem physicalRealTimeEvolution_neg_inverse_source
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (Y : Operator D) :
    physicalRealTimeEvolution H hH t (physicalRealTimeEvolution H hH (-t) Y) = Y := by
  apply hermEnergyCoordinates_injective H hH
  simp only [hermEnergyCoordinates_physicalRealTimeEvolution]
  ext i j
  simp only [bohrEvolution, ← mul_assoc, bohrPhase_mul_neg_time,
    sub_self, bohrPhase_zero_frequency, one_mul]

theorem kmsNorm_physicalRealTimeEvolution_source
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (physicalRealTimeEvolution H hH t Y) =
      kmsNorm (hermGibbs H hH β) Y := by
  unfold kmsNorm
  rw [kmsInner_physicalRealTimeEvolution]

/-- Covariance changes the input time sign, keeping the same Gibbs norm. -/
theorem kmsNorm_commutator_evolved_input
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (A * physicalRealTimeEvolution H hH (-t) Y -
          physicalRealTimeEvolution H hH (-t) Y * A) =
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t A * Y -
          Y * physicalRealTimeEvolution H hH t A) := by
  rw [← kmsNorm_physicalRealTimeEvolution_source H hH β t
    (A * physicalRealTimeEvolution H hH (-t) Y -
      physicalRealTimeEvolution H hH (-t) Y * A)]
  rw [physicalRealTimeEvolution_sub_source, physicalRealTimeEvolution_mul_source,
    physicalRealTimeEvolution_mul_source, physicalRealTimeEvolution_neg_inverse_source]

/-- Full three-axis squared-gradient propagation, before Hamiltonian incidence. -/
theorem physicalPauliFilteredGradient_time_le_incident
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) ≤
      2 * physicalPauliFilteredGradient n H hH β Y +
      (8 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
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
  have htwo (x a b : ℝ) (hx : 0 ≤ x) (hxab : x ≤ a + b) :
      x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have hs := mul_self_le_mul_self hx hxab
    nlinarith [sq_nonneg (a - b)]
  have hs := htwo _ _ _ (show 0 ≤ kmsNorm (hermGibbs H hH β)
      (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) * Y -
        Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))
      from Real.sqrt_nonneg _) h
  simp only [mul_pow, sq_abs] at hs
  nlinarith only [hs]


private theorem timeGradient_scalar_combination
    {G Gt B I C M L t : ℝ}
    (ht : Gt ≤ 2 * G + (8 * M ^ 2 * t ^ 2) * I)
    (hi : I ≤ L * B) (hb : B ≤ C ^ 2 * G) (hL : 0 ≤ L) :
    Gt ≤ (2 + 8 * M ^ 2 * t ^ 2 * L * C ^ 2) * G := by
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hb hL)
  calc
    _ ≤ 2 * G + (8 * M ^ 2 * t ^ 2) * (L * (C ^ 2 * G)) :=
      ht.trans (add_le_add (le_refl (2 * G)) (mul_le_mul_of_nonneg_left hi'
        (by positivity : (0 : ℝ) ≤ 8 * M ^ 2 * t ^ 2)))
    _ = _ := by ring

/-- The incidence premise is exactly the remaining local Hamiltonian estimate. -/
theorem physicalPauliFilteredGradient_time_le_of_incidence
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L : ℝ) (hL : 0 ≤ L)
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
      (2 + 8 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalPauliFilteredGradient n H hH β Y := by
  apply timeGradient_scalar_combination
    (physicalPauliFilteredGradient_time_le_incident n H hH β K hcomm hK t Y)
    (hinc Y) _ hL
  simpa only [kmsNorm_sq_eq_kmsInner_re_source] using
    physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y

/-- The propagated estimate acts on every original matrix input and all 3n proposals. -/
theorem physicalDllTimePlainEnergy_le_of_incidence
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L : ℝ) (hL : 0 ≤ L)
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
      (2 + 8 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he := physicalDllPlainEnergy_eq_filteredGradient hn H hH β
    (thermalUnSandwich (hermGibbs H hH β) X)
  rw [thermalSandwich_thermalUnSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)] at he
  rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn, he]
  have h := mul_le_mul_of_nonneg_left
    (physicalPauliFilteredGradient_time_le_of_incidence n H hH β K L hL hcomm hK hinc t
      (thermalUnSandwich (hermGibbs H hH β) X))
    (by positivity : 0 ≤ 1 / (6 * (n : ℝ)))
  simpa only [mul_left_comm (1 / (6 * (n : ℝ)))] using h


end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

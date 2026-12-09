module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeEven
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenTimeKmsDeviation
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Two-sided deviation of the complete physical even-time source

The negative correction is controlled by the same half-time displacement as
the positive correction. No small-time or strictly positive energy premise
is needed. The final estimate is on every original complex matrix input.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

/-- The lower correction has exactly the same coefficient as the upper correction. -/
theorem kmsNorm_timeFilteredProposal_even_commutator_ge [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) ^ 2 -
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2 ≤
      (kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P)) ^ 2 +
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P)) ^ 2) / 2 := by
  let ρ := hermGibbs H hH β
  let Q := physicalFilteredProposal H hH β P
  let W := incidentTimeUnitary H P (t / 2)
  let Z := W * Y * Wᴴ - Wᴴ * Y * W
  let M := Real.exp (|β| * K / 2)
  have hbase := kmsNorm_commutator_even_lower (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) Q W Y
    (incidentTimeUnitary_star_mul H hH P hP (t / 2))
    (incidentTimeUnitary_commute_fourthRoot H hH P hP hcomm β (t / 2))
    (physicalFilteredProposal_mul_incidentTimeUnitary H hH β P hP hPP hcomm (t / 2))
  have hWW : W * W = incidentTimeUnitary H P t :=
    incidentTimeUnitary_half_mul H hH P hP t
  have hWWstar : Wᴴ * Wᴴ = incidentTimeUnitary H P (-t) := by
    dsimp only [W]
    rw [incidentTimeUnitary_conjTranspose H hH P hP,
      incidentTimeUnitary_mul H hH P hP]
    congr 1
    ring
  rw [hWW, hWWstar] at hbase
  rw [physicalRealTimeEvolution_filtered_involution H hH β P hP hPP hcomm,
    physicalRealTimeEvolution_filtered_involution H hH β P hP hPP hcomm]
  have hleft : ‖sharp ρ Q‖ ≤ M :=
    norm_sharp_physicalFilteredProposal_le_incident H hH β P hP hPP hcomm K hK
  have hright : ‖flat ρ Q‖ ≤ M := by
    rw [norm_flat_eq_norm_sharp_of_isHermitian ρ Q
      (physicalFilteredProposal_involution_isHermitian H hH β P hP hPP hcomm)]
    exact hleft
  have hcost : (‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2 ≤ M ^ 2 := by
    have hl := mul_self_le_mul_self (norm_nonneg _) hleft
    have hr := mul_self_le_mul_self (norm_nonneg _) hright
    nlinarith
  have hZ : kmsNorm ρ Z ≤ (2 * |t|) * kmsNorm ρ
      (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
    kmsNorm_incident_halfTime_sub_le H hH β P hP hcomm t Y
  have hZsq : kmsNorm ρ Z ^ 2 ≤
      4 * t ^ 2 * kmsNorm ρ
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hZ
    simpa only [kmsNorm, ← pow_two, mul_pow, sq_abs,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using! h
  have hterm : ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) * kmsNorm ρ Z ^ 2 ≤
      (4 * M ^ 2 * t ^ 2) * kmsNorm ρ
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2 := by
    calc
      _ ≤ M ^ 2 * (4 * t ^ 2 * kmsNorm ρ
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2) :=
        mul_le_mul hcost hZsq (sq_nonneg _) (sq_nonneg M)
      _ = _ := by ring
  exact (sub_le_sub (le_refl _) hterm).trans hbase

/-- All original sites and axes occur in the lower even gradient estimate. -/
theorem physicalPauliFilteredGradient_even_time_ge_incident
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β Y -
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) +
        physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH t Y)) / 2 := by
  have hneg (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
    kmsNorm_commutator_evolved_input H hH β (-t) A Y
  simp only [neg_neg] at hneg
  unfold physicalPauliFilteredGradient
  simp_rw [← kmsNorm_sq_eq_kmsInner_re_source,
    kmsNorm_commutator_evolved_input, hneg]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    kmsNorm_timeFilteredProposal_even_commutator_ge H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p)
      (hcomm p) K (hK p) t Y)
  simpa only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] using hsum

private theorem evenTimeGradient_scalar_lower
    {G Gt B I C M L t : ℝ}
    (ht : G - (4 * M ^ 2 * t ^ 2) * I ≤ Gt)
    (hi : I ≤ L * B) (hb : B ≤ C ^ 2 * G) (hL : 0 ≤ L) :
    (1 - 4 * M ^ 2 * t ^ 2 * L * C ^ 2) * G ≤ Gt := by
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hb hL)
  calc
    _ = G - (4 * M ^ 2 * t ^ 2) * (L * (C ^ 2 * G)) := by ring
    _ ≤ G - (4 * M ^ 2 * t ^ 2) * I :=
      sub_le_sub (le_refl G) (mul_le_mul_of_nonneg_left hi'
        (by positivity : (0 : ℝ) ≤ 4 * M ^ 2 * t ^ 2))
    _ ≤ _ := ht

/-- Incidence and Gaussian recovery also control the negative deviation. -/
theorem physicalPauliFilteredGradient_even_time_ge_of_incidence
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
    (1 - 4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) * physicalPauliFilteredGradient n H hH β Y ≤
      (physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) +
        physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH t Y)) / 2 := by
  apply evenTimeGradient_scalar_lower
    (physicalPauliFilteredGradient_even_time_ge_incident n H hH β K hcomm hK t Y)
    (hinc Y) _ hL
  simpa only [kmsNorm_sq_eq_kmsInner_re_source] using
    physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y

/-- The complete original time energy has the same two-sided quadratic deviation. -/
theorem physicalDllTimePlainEnergy_even_ge_of_incidence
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
    (1 - 4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalDllTimePlainEnergy H hH β (-t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 := by
  have he := physicalDllPlainEnergy_eq_filteredGradient hn H hH β
    (thermalUnSandwich (hermGibbs H hH β) X)
  rw [thermalSandwich_thermalUnSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)] at he
  rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn,
    physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn, he]
  simp only [neg_neg]
  have h := mul_le_mul_of_nonneg_left
    (physicalPauliFilteredGradient_even_time_ge_of_incidence n H hH β K L hL hcomm hK hinc t
      (thermalUnSandwich (hermGibbs H hH β) X))
    (by positivity : 0 ≤ 1 / (6 * (n : ℝ)))
  convert h using 1 <;> ring

/-- Absolute relative deviation, including zero plain energy and every real time. -/
theorem physicalDllTimePlainEnergy_even_abs_sub_le_of_incidence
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
    |(physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        physicalDllTimePlainEnergy H hH β (-t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 -
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hl := physicalDllTimePlainEnergy_even_ge_of_incidence hn H hH β K L hL hcomm hK hinc t X
  have hu := physicalDllTimePlainEnergy_even_le_of_incidence hn H hH β K L hL hcomm hK hinc t X
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

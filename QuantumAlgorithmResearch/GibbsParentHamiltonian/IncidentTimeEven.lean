module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenTimeKmsAlgebra
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeUnitary
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Even-time control of the actual complete physical source

The exact KMS cross-term identity cancels the first-order time loss. Its
half-time displacement is controlled by the same incident commutator, so
the even average has baseline one and quadratic coefficient exactly four.
Every statement retains the original total-H Gibbs state and all 3n labels.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

/-- Exact cancellation for the actual physical evolution, before any norm estimate. -/
theorem kmsNorm_timeFilteredProposal_even_commutator_identity
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    let Q := physicalFilteredProposal H hH β P
    let W := incidentTimeUnitary H P (t / 2)
    let Z := W * Y * Wᴴ - Wᴴ * Y * W
    (kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t Q * Y - Y * physicalRealTimeEvolution H hH t Q) ^ 2 +
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-t) Q * Y - Y * physicalRealTimeEvolution H hH (-t) Q) ^ 2) / 2 -
      kmsNorm (hermGibbs H hH β) (Q * Y - Y * Q) ^ 2 =
        -(kmsInner (hermGibbs H hH β) (Q * Z) (Z * Q)).re := by
  dsimp only
  let Q := physicalFilteredProposal H hH β P
  let W := incidentTimeUnitary H P (t / 2)
  have h := kmsNorm_commutator_even_identity (hermGibbs H hH β) Q W Y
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
  rw [hWW, hWWstar] at h
  simpa only [physicalRealTimeEvolution_filtered_involution H hH β P hP hPP hcomm] using h

/-- Averaging opposite times removes the linear loss for each original proposal. -/
theorem kmsNorm_timeFilteredProposal_even_commutator_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (t : ℝ) (Y : Operator D) :
    (kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P)) ^ 2 +
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P)) ^ 2) / 2 ≤
      kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) ^ 2 +
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2 := by
  let ρ := hermGibbs H hH β
  let Q := physicalFilteredProposal H hH β P
  let W := incidentTimeUnitary H P (t / 2)
  let Z := W * Y * Wᴴ - Wᴴ * Y * W
  let M := Real.exp (|β| * K / 2)
  have hbase := kmsNorm_commutator_even_le (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) Q W Y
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
  exact hbase.trans (add_le_add (le_refl _) hterm)

/-- The full three-axis even gradient before the Hamiltonian incidence estimate. -/
theorem physicalPauliFilteredGradient_even_time_le_incident
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) +
      physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH t Y)) / 2 ≤
      physicalPauliFilteredGradient n H hH β Y +
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 := by
  have hneg (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
    kmsNorm_commutator_evolved_input H hH β (-t) A Y
  simp only [neg_neg] at hneg
  unfold physicalPauliFilteredGradient
  simp_rw [← kmsNorm_sq_eq_kmsInner_re_source,
    kmsNorm_commutator_evolved_input, hneg]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    kmsNorm_timeFilteredProposal_even_commutator_le H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p)
      (hcomm p) K (hK p) t Y)
  simpa only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

private theorem evenTimeGradient_scalar_combination
    {G Gt B I C M L t : ℝ}
    (ht : Gt ≤ G + (4 * M ^ 2 * t ^ 2) * I)
    (hi : I ≤ L * B) (hb : B ≤ C ^ 2 * G) (hL : 0 ≤ L) :
    Gt ≤ (1 + 4 * M ^ 2 * t ^ 2 * L * C ^ 2) * G := by
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hb hL)
  calc
    _ ≤ G + (4 * M ^ 2 * t ^ 2) * (L * (C ^ 2 * G)) :=
      ht.trans (add_le_add (le_refl G) (mul_le_mul_of_nonneg_left hi'
        (by positivity : (0 : ℝ) ≤ 4 * M ^ 2 * t ^ 2)))
    _ = _ := by ring

/-- The same-Gibbs incidence bound controls the complete even gradient. -/
theorem physicalPauliFilteredGradient_even_time_le_of_incidence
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
    (physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) +
      physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH t Y)) / 2 ≤
      (1 + 4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalPauliFilteredGradient n H hH β Y := by
  apply evenTimeGradient_scalar_combination
    (physicalPauliFilteredGradient_even_time_le_incident n H hH β K hcomm hK t Y)
    (hinc Y) _ hL
  simpa only [kmsNorm_sq_eq_kmsInner_re_source] using
    physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y

/-- Exact original 1/(6n) normalization, for every complex physical input matrix. -/
theorem physicalDllTimePlainEnergy_even_le_of_incidence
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
    (physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
      physicalDllTimePlainEnergy H hH β (-t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 ≤
      (1 + 4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he := physicalDllPlainEnergy_eq_filteredGradient hn H hH β
    (thermalUnSandwich (hermGibbs H hH β) X)
  rw [thermalSandwich_thermalUnSandwich (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)] at he
  rw [physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn,
    physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn, he]
  simp only [neg_neg]
  have h := mul_le_mul_of_nonneg_left
    (physicalPauliFilteredGradient_even_time_le_of_incidence n H hH β K L hL hcomm hK hinc t
      (thermalUnSandwich (hermGibbs H hH β) X))
    (by positivity : 0 ≤ 1 / (6 * (n : ℝ)))
  convert h using 1 <;> ring

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

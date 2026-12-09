import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductNormalizedIncidence
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductSupportCount
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Physical incidence controlled by the number of distinct input sites

The locality parameter counts sites, not repeated letters. Unit-phase
normalization bounds each commutator, while the even parity of the three
actual axis flips bounds the original complete affected-proposal sum.
The Hamiltonian and its coefficient/local-strength representation stay fixed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

/-- For site-distinct words the actual list length is the support cardinality. -/
theorem pauliProduct_length_eq_support_card_of_nodup
    (L : List (Fin n × Fin 3)) (hL : (L.map Prod.fst).Nodup) :
    L.length = (pauliProductSupport L).card := by
  simpa only [pauliProductSupport, List.length_map] using
    (List.toFinset_card_of_nodup hL).symm

/-- A support-size bound suffices after unit-phase normalization, even when
an input list repeats a site arbitrarily many times. -/
theorem kmsNorm_pauliProduct_commutator_sq_le_support_of_card
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : (pauliProductSupport L).card ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) * (M ^ (k - 1)) ^ 2) *
        ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
  obtain ⟨z, R, hz, hR, _, hsupport, hprod⟩ :=
    pauliProduct_exists_phase_normalization L
  have hlen : R.length ≤ k := by
    rw [pauliProduct_length_eq_support_card_of_nodup R hR]
    exact (Finset.card_le_card hsupport).trans hk
  rw [kmsNorm_pauliProduct_commutator_eq_of_unit_phase ρ Y L R z hz hprod]
  refine (kmsNorm_pauliProduct_commutator_sq_le_support_nodup hρ R Y M hM k
    hlen hR hsharp hflat).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsupport
    (fun i _ _ => pauliSiteGradient_nonneg ρ Y i)

variable {ι : Type*} [Fintype ι]

/-- Finite physical incidence counting lifts any proved uniform support word bound. -/
theorem pauliProduct_incidentGradient_le_of_word_bound_support_card
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K B : ℝ) (hK0 : 0 ≤ K) (hB : 0 ≤ B)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hword : ∀ j, kmsNorm ρ (pauliProduct (w j) * Y - Y * pauliProduct (w j)) ^ 2 ≤
      B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (2 * (k : ℝ) * K ^ 2 * B) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  let v (j : ι) := |J j| * kmsNorm ρ (pauliProduct (w j) * Y - Y * pauliProduct (w j)) ^ 2
  have hv (j : ι) : 0 ≤ v j := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hstart : (∑ p : Fin n × Fin 3,
      kmsNorm ρ (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      K * (2 * (k : ℝ) * ∑ j, v j) := by
    calc
      _ ≤ ∑ p : Fin n × Fin 3, K * ∑ j ∈ pauliProductAffectedTerms w p, v j :=
        Finset.sum_le_sum (fun p _ => kmsNorm_incident_pauliProduct_sq_le w J ρ Y K hK p)
      _ = K * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p, v j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_pauliProductAffectedTerms_weights_le_support_card w v hv k hk) hK0
  have hsupport : (∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) ≤
      K * ∑ i, pauliSiteGradient ρ Y i := by
    rw [sum_pauliProductSupport_weights, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hK i) (pauliSiteGradient_nonneg ρ Y i))
  have hsumword : (∑ j, v j) ≤ B * (K * ∑ i, pauliSiteGradient ρ Y i) := by
    calc
      _ ≤ ∑ j, |J j| * (B *
          ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hword j) (abs_nonneg (J j)))
      _ = B * ∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsupport hB
  calc
    _ ≤ K * (2 * (k : ℝ) * ∑ j, v j) := hstart
    _ ≤ K * (2 * (k : ℝ) * (B * (K * ∑ i, pauliSiteGradient ρ Y i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumword
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hK0
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [pauliSiteGradient]
      ring

/-- Finite physical incidence with arbitrary words and local multipliers. -/
theorem pauliProduct_incidentGradient_le_of_multipliers_support_card
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (2 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  calc
    _ ≤ (2 * (k : ℝ) * K ^ 2 * ((k : ℝ) * (M ^ (k - 1)) ^ 2)) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
      pauliProduct_incidentGradient_le_of_word_bound_support_card w J ρ Y K
        ((k : ℝ) * (M ^ (k - 1)) ^ 2) hK0 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        k hk hK (fun j => kmsNorm_pauliProduct_commutator_sq_le_support_of_card
          hρ (w j) Y M hM k (hk j) hsharp hflat)
    _ = _ := by ring

/-- The actual complete physical incidence estimate has no external hinc or matrix-sign premise. -/
theorem physicalPauliIncidentGradient_le_pauliProductHamiltonian_support_card
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      pauliProductIncidenceNodupConstant β K k *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  let H := pauliProductHamiltonian w J
  let M := Real.exp (|β| * K / 2)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hsharp (p : Fin n × Fin 3) : ‖sharp (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M := by
    apply (norm_sharp_hermGibbs_le_incidentExp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p)
      (commute_pauliProductHamiltonian_conjugate w J hpair p)).trans
    apply Real.exp_le_exp.mpr
    have hnorm := norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK p
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm (abs_nonneg β)) (by norm_num)
  have hflat (p : Fin n × Fin 3) : ‖flat (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M := by
    rw [norm_flat_eq_norm_sharp_of_isHermitian _ _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)]
    exact hsharp p
  exact pauliProduct_incidentGradient_le_of_multipliers_support_card w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    Y K M hK0 hM k hk hK hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian

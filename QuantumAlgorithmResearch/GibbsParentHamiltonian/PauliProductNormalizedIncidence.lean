import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductPhaseNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# The k-squared physical incidence estimate for arbitrary Pauli words

Normalize only each commutator norm: unit scalar phases disappear there.
The Hamiltonian, real coefficients, Gibbs state and physical proposals are
never replaced. Thus even anti-Hermitian individual words are allowed when
the total Hamiltonian is Hermitian, exactly as in the original model.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

/-- Unit phase normalization preserves the actual KMS commutator norm. -/
theorem kmsNorm_pauliProduct_commutator_eq_of_unit_phase
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (L R : List (Fin n × Fin 3))
    (z : ℂ) (hz : ‖z‖ = 1) (h : pauliProduct L = z • pauliProduct R) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) =
      kmsNorm ρ (pauliProduct R * Y - Y * pauliProduct R) := by
  rw [h, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNorm_smul_source, hz, one_mul]

/-- The site-distinct estimate applies to every ordered word, with its original
support and length bound. No total or termwise Hermiticity is used here. -/
theorem kmsNorm_pauliProduct_commutator_sq_le_support_normalized
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) * (M ^ (k - 1)) ^ 2) *
        ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
  obtain ⟨z, R, hz, hR, hlen, hsupport, hprod⟩ :=
    pauliProduct_exists_phase_normalization L
  rw [kmsNorm_pauliProduct_commutator_eq_of_unit_phase ρ Y L R z hz hprod]
  refine (kmsNorm_pauliProduct_commutator_sq_le_support_nodup hρ R Y M hM k
    (hlen.trans hk) hR hsharp hflat).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsupport
    (fun i _ _ => pauliSiteGradient_nonneg ρ Y i)

variable {ι : Type*} [Fintype ι]

/-- Finite physical incidence with arbitrary words and local multipliers. -/
theorem pauliProduct_incidentGradient_le_of_multipliers_normalized
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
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
      pauliProduct_incidentGradient_le_of_word_bound w J ρ Y K
        ((k : ℝ) * (M ^ (k - 1)) ^ 2) hK0 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        k hk hK (fun j => kmsNorm_pauliProduct_commutator_sq_le_support_normalized
          hρ (w j) Y M hM k (hk j) hsharp hflat)
    _ = _ := by ring

/-- The actual complete physical incidence estimate has no external hinc or matrix-sign premise. -/
theorem physicalPauliIncidentGradient_le_pauliProductHamiltonian_normalized
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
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
  exact pauliProduct_incidentGradient_le_of_multipliers_normalized w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    Y K M hK0 hM k hk hK hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian

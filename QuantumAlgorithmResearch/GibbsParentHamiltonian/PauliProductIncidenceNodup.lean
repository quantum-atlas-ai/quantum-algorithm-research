module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidenceRefined
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Incidence bounds for words with distinct sites

Site uniqueness avoids counting the same site gradient once for every letter.
The resulting physical coefficient has k squared instead of k cubed. The
arbitrary-word bound remains available without this additional hypothesis.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

/-- A word with distinct sites spends each site's gradient at most once. -/
theorem pauliProduct_letterGradient_le_support_of_nodup
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (L : List (Fin n × Fin 3))
    (hnodup : (L.map Prod.fst).Nodup) :
    (∑ r ∈ Finset.range L.length,
      kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
        Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!) ^ 2) ≤
      ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
  revert hnodup
  induction L with
  | nil => intro _; simp [pauliProductSupport]
  | cons p L ih =>
      intro hnodup
      have hn : p.1 ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using hnodup
      have hp : p.1 ∉ pauliProductSupport L := by
        simpa only [pauliProductSupport, List.mem_toFinset] using hn.1
      have hsingle := Finset.single_le_sum
        (f := fun α : Fin 3 => kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (p.1, α) * Y -
          Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (p.1, α)) ^ 2)
        (s := Finset.univ) (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
      change kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 ≤
        pauliSiteGradient ρ Y p.1 at hsingle
      have hs : pauliProductSupport (p :: L) = insert p.1 (pauliProductSupport L) := by
        simp [pauliProductSupport]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [hs, Finset.sum_insert hp]
      simpa only [add_comm] using add_le_add (ih hn.2) hsingle

/-- Site uniqueness removes one factor of the uniform word length. -/
theorem kmsNorm_pauliProduct_commutator_sq_le_support_nodup
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hnodup : (L.map Prod.fst).Nodup)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) * (M ^ (k - 1)) ^ 2) * ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
  let d (r : ℕ) := kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
    Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!)
  let S := ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => pauliSiteGradient_nonneg ρ Y i)
  have hd (r : ℕ) : 0 ≤ d r := Real.sqrt_nonneg _
  have hsumSq : (∑ r ∈ Finset.range L.length, d r ^ 2) ≤ S := by
    exact pauliProduct_letterGradient_le_support_of_nodup ρ Y L hnodup
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range L.length)
    (r := d) (f := fun _ => (1 : ℝ)) (g := fun r => d r ^ 2)
    (fun _ _ => by norm_num) (fun _ _ => sq_nonneg _) (fun _ _ => le_of_eq (by ring))
  have hcs' : (∑ r ∈ Finset.range L.length, d r) ^ 2 ≤
      (L.length : ℝ) * ∑ r ∈ Finset.range L.length, d r ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hcs
  have hcsFinal : (∑ r ∈ Finset.range L.length, d r) ^ 2 ≤ (k : ℝ) * S := by
    calc
      _ ≤ (L.length : ℝ) * ∑ r ∈ Finset.range L.length, d r ^ 2 := hcs'
      _ ≤ (L.length : ℝ) * S :=
        mul_le_mul_of_nonneg_left hsumSq (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hS
  have hnorm := kmsNorm_pauliProduct_commutator_le_sum_refined hρ L Y M hM k hk hsharp hflat
  change kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ≤
    M ^ (k - 1) * ∑ r ∈ Finset.range L.length, d r at hnorm
  have hnorm0 : 0 ≤ kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) := Real.sqrt_nonneg _
  have hbound0 : 0 ≤ M ^ (k - 1) * ∑ r ∈ Finset.range L.length, d r :=
    mul_nonneg (pow_nonneg (le_trans (by norm_num) hM) _) (Finset.sum_nonneg (fun r _ => hd r))
  have hprod := mul_nonneg (sub_nonneg.mpr hnorm) (add_nonneg hbound0 hnorm0)
  have hsquare : kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      (M ^ (k - 1)) ^ 2 * (∑ r ∈ Finset.range L.length, d r) ^ 2 := by nlinarith only [hprod]
  calc
    _ ≤ (M ^ (k - 1)) ^ 2 * (∑ r ∈ Finset.range L.length, d r) ^ 2 := hsquare
    _ ≤ (M ^ (k - 1)) ^ 2 * ((k : ℝ) * S) :=
      mul_le_mul_of_nonneg_left hcsFinal (sq_nonneg _)
    _ = _ := by dsimp only [S]; ring

variable {ι : Type*} [Fintype ι]

/-- Finite physical incidence with site-distinct words and local multipliers. -/
theorem pauliProduct_incidentGradient_le_of_multipliers_nodup
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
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
        k hk hK (fun j => kmsNorm_pauliProduct_commutator_sq_le_support_nodup
          hρ (w j) Y M hM k (hk j) (hnodup j) hsharp hflat)
    _ = _ := by ring

/-- The complete incidence coefficient for words with distinct sites. -/
noncomputable def pauliProductIncidenceNodupConstant (β K : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 2 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2

theorem pauliProductIncidenceNodupConstant_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductIncidenceNodupConstant β K k := by
  unfold pauliProductIncidenceNodupConstant
  positivity

/-- The actual complete physical incidence estimate has no external hinc or matrix-sign premise. -/
theorem physicalPauliIncidentGradient_le_pauliProductHamiltonian_nodup
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hnodup : ∀ j, ((w j).map Prod.fst).Nodup)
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
  exact pauliProduct_incidentGradient_le_of_multipliers_nodup w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    Y K M hK0 hM k hk hK hnodup hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian

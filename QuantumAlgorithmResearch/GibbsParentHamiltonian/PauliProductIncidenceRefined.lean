module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductIncidence
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Incidence bounds using the actual prefix and suffix lengths

The two words surrounding one differentiated letter contain a total of
length minus one letters. Their Gibbs multiplier costs therefore combine
before the uniform length bound is applied. This improves the exponential
constant for the same model, including words with repeated sites or axes.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

private theorem sharp_mul_refined {D : ℕ} {ρ : Operator D} (hρ : ρ.PosDef)
    (A B : Operator D) : sharp ρ (A * B) = sharp ρ A * sharp ρ B := by
  unfold sharp
  symm
  calc
    _ = fourthRoot ρ * A * ((fourthRoot ρ)⁻¹ * fourthRoot ρ) * B * (fourthRoot ρ)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [fourthRoot_inv_mul hρ, mul_one]; simp only [Matrix.mul_assoc]

private theorem flat_mul_refined {D : ℕ} {ρ : Operator D} (hρ : ρ.PosDef)
    (A B : Operator D) : flat ρ (A * B) = flat ρ A * flat ρ B := by
  unfold flat
  symm
  calc
    _ = (fourthRoot ρ)⁻¹ * A * (fourthRoot ρ * (fourthRoot ρ)⁻¹) * B * fourthRoot ρ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [fourthRoot_mul_inv hρ, mul_one]; simp only [Matrix.mul_assoc]

private theorem norm_sharp_list_prod_refined {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hρ : ρ.PosDef) (L : List (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ A ∈ L, ‖sharp ρ A‖ ≤ M) : ‖sharp ρ L.prod‖ ≤ M ^ L.length := by
  revert hL
  induction L with
  | nil => intro _; simp [sharp, fourthRoot_mul_inv hρ]
  | cons A L ih =>
      intro hL
      rw [List.prod_cons, sharp_mul_refined hρ, List.length_cons]
      calc
        _ ≤ ‖sharp ρ A‖ * ‖sharp ρ L.prod‖ := norm_mul_le _ _
        _ ≤ M * M ^ L.length := mul_le_mul (hL A (by simp))
          (ih (fun B hB => hL B (by simp [hB]))) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring

private theorem norm_flat_list_prod_refined {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hρ : ρ.PosDef) (L : List (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ A ∈ L, ‖flat ρ A‖ ≤ M) : ‖flat ρ L.prod‖ ≤ M ^ L.length := by
  revert hL
  induction L with
  | nil => intro _; simp [flat, fourthRoot_inv_mul hρ]
  | cons A L ih =>
      intro hL
      rw [List.prod_cons, flat_mul_refined hρ, List.length_cons]
      calc
        _ ≤ ‖flat ρ A‖ * ‖flat ρ L.prod‖ := norm_mul_le _ _
        _ ≤ M * M ^ L.length := mul_le_mul (hL A (by simp))
          (ih (fun B hB => hL B (by simp [hB]))) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring

/-- Each differentiated letter leaves at most k minus one multiplier factors in total. -/
theorem kmsNorm_pauliProduct_commutator_le_sum_refined
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ≤
      M ^ (k - 1) * ∑ r ∈ Finset.range L.length,
        kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
          Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!) := by
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hcost (r : ℕ) (hr : r < L.length) :
      ‖sharp ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r).prod‖ *
          ‖flat ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1)).prod‖ ≤ M ^ (k - 1) := by
    have hleft : ‖sharp ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r).prod‖ ≤
        M ^ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r).length := by
      apply norm_sharp_list_prod_refined hρ _ M hM0
      intro A hA
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hA)
      exact hsharp p
    have hright : ‖flat ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1)).prod‖ ≤
        M ^ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1)).length := by
      apply norm_flat_list_prod_refined hρ _ M hM0
      intro A hA
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hA)
      exact hflat p
    calc
      _ ≤ M ^ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r).length *
          M ^ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1)).length :=
        mul_le_mul hleft hright (norm_nonneg _) (pow_nonneg hM0 _)
      _ = M ^ (L.length - 1) := by
        rw [← pow_add]
        congr 1
        simp only [List.length_take, List.length_drop, List.length_map]
        omega
      _ ≤ _ := pow_le_pow_right₀ hM (by omega)
  refine (kmsNorm_list_prod_commutator_le hρ (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) Y).trans ?_
  rw [List.length_map, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_right (hcost r (Finset.mem_range.mp hr)) (Real.sqrt_nonneg _)

/-- The same support estimate with the combined prefix and suffix multiplier cost. -/
theorem kmsNorm_pauliProduct_commutator_sq_le_support_refined
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) ^ 2 * (M ^ (k - 1)) ^ 2) * ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
  let d (r : ℕ) := kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
    Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!)
  let S := ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => pauliSiteGradient_nonneg ρ Y i)
  have hd (r : ℕ) : 0 ≤ d r := Real.sqrt_nonneg _
  have hsingle (r : ℕ) (hr : r < L.length) : d r ^ 2 ≤ S := by
    have hrM : r < (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).length := by simpa only [List.length_map] using hr
    have hmem : L[r] ∈ L := List.getElem_mem hr
    have hsite : (L[r]).1 ∈ pauliProductSupport L := by
      simp only [pauliProductSupport, List.mem_toFinset, List.mem_map]
      exact ⟨L[r], hmem, rfl⟩
    dsimp only [d]
    rw [getElem!_pos (c := L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) (i := r) hrM, List.getElem_map]
    calc
      _ ≤ pauliSiteGradient ρ Y (L[r]).1 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (L[r]).2)
      _ ≤ S := Finset.single_le_sum (fun i _ => pauliSiteGradient_nonneg ρ Y i) hsite
  have hsumSq : (∑ r ∈ Finset.range L.length, d r ^ 2) ≤ (k : ℝ) * S := by
    calc
      _ ≤ ∑ _r ∈ Finset.range L.length, S :=
        Finset.sum_le_sum (fun r hr => hsingle r (Finset.mem_range.mp hr))
      _ = (L.length : ℝ) * S := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hS
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range L.length)
    (r := d) (f := fun _ => (1 : ℝ)) (g := fun r => d r ^ 2)
    (fun _ _ => by norm_num) (fun _ _ => sq_nonneg _) (fun _ _ => le_of_eq (by ring))
  have hcs' : (∑ r ∈ Finset.range L.length, d r) ^ 2 ≤
      (L.length : ℝ) * ∑ r ∈ Finset.range L.length, d r ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hcs
  have hcsFinal : (∑ r ∈ Finset.range L.length, d r) ^ 2 ≤ (k : ℝ) ^ 2 * S := by
    calc
      _ ≤ (L.length : ℝ) * ∑ r ∈ Finset.range L.length, d r ^ 2 := hcs'
      _ ≤ (L.length : ℝ) * ((k : ℝ) * S) :=
        mul_le_mul_of_nonneg_left hsumSq (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * ((k : ℝ) * S) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg (Nat.cast_nonneg _) hS)
      _ = _ := by ring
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
    _ ≤ (M ^ (k - 1)) ^ 2 * ((k : ℝ) ^ 2 * S) :=
      mul_le_mul_of_nonneg_left hcsFinal (sq_nonneg _)
    _ = _ := by dsimp only [S]; ring

variable {ι : Type*} [Fintype ι]

/-- Finite physical incidence counting lifts any proved uniform support word bound. -/
theorem pauliProduct_incidentGradient_le_of_word_bound
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K B : ℝ) (hK0 : 0 ≤ K) (hB : 0 ≤ B)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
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
        (sum_pauliProductAffectedTerms_weights_le w v hv k hk) hK0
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

/-- Refined incidence for the same arbitrary-word model and local multipliers. -/
theorem pauliProduct_incidentGradient_le_of_multipliers_refined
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
      (2 * (k : ℝ) ^ 3 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  calc
    _ ≤ (2 * (k : ℝ) * K ^ 2 * ((k : ℝ) ^ 2 * (M ^ (k - 1)) ^ 2)) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
      pauliProduct_incidentGradient_le_of_word_bound w J ρ Y K
        ((k : ℝ) ^ 2 * (M ^ (k - 1)) ^ 2) hK0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        k hk hK (fun j => kmsNorm_pauliProduct_commutator_sq_le_support_refined
          hρ (w j) Y M hM k (hk j) hsharp hflat)
    _ = _ := by ring

/-- Combined word lengths remove the separate uniform prefix and suffix overestimate. -/
noncomputable def pauliProductIncidenceRefinedConstant (β K : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ (k - 1)) ^ 2

theorem pauliProductIncidenceRefinedConstant_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductIncidenceRefinedConstant β K k := by
  unfold pauliProductIncidenceRefinedConstant
  positivity

/-- The new coefficient improves the old one under precisely its nonnegative-strength assumption. -/
theorem pauliProductIncidenceRefinedConstant_le (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) :
    pauliProductIncidenceRefinedConstant β K k ≤ pauliProductIncidenceConstant β K k := by
  unfold pauliProductIncidenceRefinedConstant pauliProductIncidenceConstant
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)

/-- The actual complete physical incidence estimate has no external hinc or matrix-sign premise. -/
theorem physicalPauliIncidentGradient_le_pauliProductHamiltonian_refined
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      pauliProductIncidenceRefinedConstant β K k *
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
  exact pauliProduct_incidentGradient_le_of_multipliers_refined w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    Y K M hK0 hM k hk hK hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian

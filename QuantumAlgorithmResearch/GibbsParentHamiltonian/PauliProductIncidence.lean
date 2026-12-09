module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliHamiltonianIncidence
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WordCommutatorBounds
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Actual finite local-Pauli products and a size-independent incidence estimate

Interactions are actual products of the original localPauliMatrix operators.
Their matrix signs, affected proposals and support are derived, not assumed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

def pauliAxisXBits (q : Fin n × Fin 3) : PauliBits n :=
  if q.2 = 2 then 0 else Pi.single q.1 1

def pauliAxisZBits (q : Fin n × Fin 3) : PauliBits n :=
  if q.2 = 0 then 0 else Pi.single q.1 1

private theorem pauliWordYCount_single (i : Fin n) :
    pauliWordYCount (Pi.single i 1) (Pi.single i 1) = 1 := by
  have hs : (Finset.univ.filter fun j : Fin n =>
      ((Pi.single i (1 : ZMod 2)) : PauliBits n) j = 1 ∧ ((Pi.single i (1 : ZMod 2)) : PauliBits n) j = 1) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_apply, h]
  simp only [pauliWordYCount, hs, Finset.card_singleton]

/-- Every original physical axis is represented by the same CSS bit-word model. -/
theorem physicalPauliWord_axis (q : Fin n × Fin 3) :
    physicalPauliWord n (pauliAxisXBits q) (pauliAxisZBits q) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q := by
  rcases q with ⟨i, α⟩
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 by omega) with rfl | rfl | rfl
  · change physicalPauliWord n (Pi.single i 1) 0 = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i
    unfold physicalPauliWord pauliXWord pauliZWord Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
    simp [pauliWordYCount]
  · change physicalPauliWord n (Pi.single i 1) (Pi.single i 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i
    rw [physicalPauliWord, pauliWordYCount_single, pow_one]
    rfl
  · change physicalPauliWord n 0 (Pi.single i 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i
    unfold physicalPauliWord pauliXWord pauliZWord Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
    simp [pauliWordYCount]

def pauliLetterAnticommutes (p q : Fin n × Fin 3) : Prop :=
  p.1 = q.1 ∧ p.2 ≠ q.2

instance (p q : Fin n × Fin 3) : Decidable (pauliLetterAnticommutes p q) := by
  unfold pauliLetterAnticommutes
  infer_instance

theorem pauliWordAffected_axis (p q : Fin n × Fin 3) :
    pauliWordAffected (pauliAxisXBits q) (pauliAxisZBits q) p ↔
      pauliLetterAnticommutes p q := by
  rcases p with ⟨i, α⟩
  rcases q with ⟨j, γ⟩
  fin_cases α <;> fin_cases γ <;> by_cases h : i = j <;>
    simp [pauliWordAffected, pauliAxisXBits, pauliAxisZBits,
      pauliLetterAnticommutes, Pi.single_apply, h, eq_comm]

theorem localPauliMatrix_conjugate_localPauliMatrix (p q : Fin n × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if pauliLetterAnticommutes p q then -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q)
      else Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q := by
  simpa only [pauliWordAffected_axis, physicalPauliWord_axis] using
    localPauliMatrix_conjugate_physicalPauliWord n (pauliAxisXBits q) (pauliAxisZBits q) p

noncomputable def pauliProduct (L : List (Fin n × Fin 3)) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).prod

def pauliProductSupport (L : List (Fin n × Fin 3)) : Finset (Fin n) :=
  (L.map Prod.fst).toFinset

def pauliProductFlip (p : Fin n × Fin 3) : List (Fin n × Fin 3) → Bool
  | [] => false
  | q :: L => Bool.xor (decide (pauliLetterAnticommutes p q)) (pauliProductFlip p L)

def pauliProductAffected (p : Fin n × Fin 3) (L : List (Fin n × Fin 3)) : Prop :=
  pauliProductFlip p L = true

instance (p : Fin n × Fin 3) (L : List (Fin n × Fin 3)) :
    Decidable (pauliProductAffected p L) := by
  unfold pauliProductAffected
  infer_instance

private theorem conjugate_mul_of_involution {D : ℕ} (P A B : Operator D)
    (hP : P * P = 1) :
    P * (A * B) * P = (P * A * P) * (P * B * P) := by
  symm
  calc
    _ = P * A * (P * P) * B * P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, mul_one]; simp only [Matrix.mul_assoc]

/-- Full product conjugation, including all physical Y signs. -/
theorem localPauliMatrix_conjugate_pauliProduct (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if pauliProductAffected p L then -(pauliProduct L) else pauliProduct L := by
  induction L with
  | nil => simp [pauliProduct, pauliProductAffected, pauliProductFlip,
      Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul]
  | cons q L ih =>
      change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) *
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p = _
      rw [conjugate_mul_of_involution _ _ _ (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p),
        localPauliMatrix_conjugate_localPauliMatrix, ih]
      by_cases h : pauliLetterAnticommutes p q <;>
        cases hL : pauliProductFlip p L <;>
        simp [pauliProductAffected, pauliProductFlip, pauliProduct,
          h, hL]

theorem pauliProductFlip_of_not_mem_support (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (hp : p.1 ∉ pauliProductSupport L) :
    pauliProductFlip p L = false := by
  revert hp
  induction L with
  | nil => intro _; rfl
  | cons q L ih =>
      intro hp
      have hq : p.1 ≠ q.1 := by
        intro h
        apply hp
        simp [pauliProductSupport, h]
      have ht : p.1 ∉ pauliProductSupport L := by
        intro h
        apply hp
        simpa only [pauliProductSupport, List.map_cons, List.toFinset_cons,
          Finset.mem_insert] using Or.inr h
      have hnot : ¬ pauliLetterAnticommutes p q := fun h => hq h.1
      simp [pauliProductFlip, hnot, ih ht]

theorem pauliProductAffected_support (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (hp : pauliProductAffected p L) :
    p.1 ∈ pauliProductSupport L := by
  by_contra h
  have hf := pauliProductFlip_of_not_mem_support p L h
  simp [pauliProductAffected, hf] at hp

theorem norm_pauliProduct_le_one (L : List (Fin n × Fin 3)) : ‖pauliProduct L‖ ≤ 1 := by
  induction L with
  | nil => simp [pauliProduct]
  | cons q L ih =>
      change ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L‖ ≤ 1
      have hq := opNorm_eq_one_of_hermitian_involution (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n q) (Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n q)
      calc
        _ ≤ ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q‖ * ‖pauliProduct L‖ := norm_mul_le _ _
        _ ≤ 1 := by rw [hq, one_mul]; exact ih

theorem sum_pauliLetterAnticommutes (q : Fin n × Fin 3) :
    (∑ p : Fin n × Fin 3, if pauliLetterAnticommutes p q then (1 : ℝ) else 0) = 2 := by
  rw [Fintype.sum_prod_type]
  have hi (i : Fin n) :
      (∑ α : Fin 3, if pauliLetterAnticommutes (i, α) q then (1 : ℝ) else 0) =
        if i = q.1 then 2 else 0 := by
    rw [Fin.sum_univ_three]
    rcases q with ⟨j, γ⟩
    fin_cases γ <;> by_cases h : i = j <;> simp [pauliLetterAnticommutes, h] <;> norm_num
  simp_rw [hi]
  simp

/-- Repetitions can only reduce the parity incidence relative to the 2-per-letter count. -/
theorem sum_pauliProductAffected_le (L : List (Fin n × Fin 3)) :
    (∑ p : Fin n × Fin 3, if pauliProductAffected p L then (1 : ℝ) else 0) ≤
      2 * (L.length : ℝ) := by
  induction L with
  | nil => simp [pauliProductAffected, pauliProductFlip]
  | cons q L ih =>
      have hp (p : Fin n × Fin 3) :
          (if pauliProductAffected p (q :: L) then (1 : ℝ) else 0) ≤
            (if pauliLetterAnticommutes p q then 1 else 0) +
              (if pauliProductAffected p L then 1 else 0) := by
        by_cases h : pauliLetterAnticommutes p q <;>
          cases hL : pauliProductFlip p L <;>
          simp [pauliProductAffected, pauliProductFlip, h, hL]
      have hs := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hp p)
      rw [Finset.sum_add_distrib, sum_pauliLetterAnticommutes] at hs
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

variable {ι : Type*} [Fintype ι]

def pauliProductAffectedTerms (w : ι → List (Fin n × Fin 3))
    (p : Fin n × Fin 3) : Finset ι :=
  Finset.univ.filter fun j => pauliProductAffected p (w j)

def pauliProductIncidentTerms (w : ι → List (Fin n × Fin 3)) (i : Fin n) : Finset ι :=
  Finset.univ.filter fun j => i ∈ pauliProductSupport (w j)

noncomputable def pauliProductLocalStrength (w : ι → List (Fin n × Fin 3))
    (J : ι → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ pauliProductIncidentTerms w i, |J j|

noncomputable def pauliProductHamiltonian (w : ι → List (Fin n × Fin 3))
    (J : ι → ℝ) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  ∑ j, (J j : ℂ) • pauliProduct (w j)

theorem pauliProductAffectedTerms_strength_le (w : ι → List (Fin n × Fin 3))
    (J : ι → ℝ) (p : Fin n × Fin 3) :
    (∑ j ∈ pauliProductAffectedTerms w p, |J j|) ≤ pauliProductLocalStrength w J p.1 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [pauliProductIncidentTerms, Finset.mem_filter, Finset.mem_univ, true_and]
    exact pauliProductAffected_support p (w j) hj
  · intro j _ _
    exact abs_nonneg (J j)

private theorem weighted_pauliProduct_conjugation [DecidableEq ι] (w : ι → List (Fin n × Fin 3))
    (J : ι → ℝ) (p : Fin n × Fin 3) (j : ι) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * ((J j : ℂ) • pauliProduct (w j)) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if j ∈ pauliProductAffectedTerms w p then -((J j : ℂ) • pauliProduct (w j))
      else (J j : ℂ) • pauliProduct (w j) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, localPauliMatrix_conjugate_pauliProduct,
    pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

theorem incidentHamiltonian_pauliProductHamiltonian (w : ι → List (Fin n × Fin 3))
    (J : ι → ℝ) (p : Fin n × Fin 3) :
    incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      ∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) • pauliProduct (w j) := by
  classical
  exact incidentHamiltonian_sum_of_conjugation_signs _ _ _
    (weighted_pauliProduct_conjugation w J p)

theorem norm_incidentHamiltonian_pauliProductHamiltonian_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    ‖incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K := by
  rw [incidentHamiltonian_pauliProductHamiltonian]
  calc
    _ ≤ ∑ j ∈ pauliProductAffectedTerms w p, ‖(J j : ℂ) • pauliProduct (w j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ pauliProductAffectedTerms w p, |J j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (norm_pauliProduct_le_one (w j)) (abs_nonneg (J j))
    _ ≤ pauliProductLocalStrength w J p.1 := pauliProductAffectedTerms_strength_le w J p
    _ ≤ K := hK p.1

theorem commute_pauliProductHamiltonian_conjugate
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hpair : ∀ j k, Commute (pauliProduct (w j)) (pauliProduct (w k)))
    (p : Fin n × Fin 3) :
    Commute (pauliProductHamiltonian w J)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
  classical
  apply commute_sum_conjugate_of_pairwise_conjugation_signs
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) (fun j => (J j : ℂ) • pauliProduct (w j))
    (pauliProductAffectedTerms w p)
  · intro j k
    change ((J j : ℂ) • pauliProduct (w j)) * ((J k : ℂ) • pauliProduct (w k)) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [(hpair j k).eq]
    congr 1
    ring
  · exact weighted_pauliProduct_conjugation w J p

/-- Complete original-axis counting for an arbitrary nonnegative interaction weight. -/
theorem sum_pauliProductAffectedTerms_weights_le
    (w : ι → List (Fin n × Fin 3)) (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k) :
    (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p, v j) ≤
      2 * (k : ℝ) * ∑ j, v j := by
  simp only [pauliProductAffectedTerms, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have heq : (∑ p : Fin n × Fin 3, if pauliProductAffected p (w j) then v j else 0) =
      (∑ p : Fin n × Fin 3, if pauliProductAffected p (w j) then (1 : ℝ) else 0) * v j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (hv j)
  exact (sum_pauliProductAffected_le (w j)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk j)) (by norm_num))

/-- A weighted square estimate for the actual incident commutator. -/
theorem kmsNorm_incident_pauliProduct_sq_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    kmsNorm ρ (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 ≤
      K * ∑ j ∈ pauliProductAffectedTerms w p,
        |J j| * kmsNorm ρ (pauliProduct (w j) * Y - Y * pauliProduct (w j)) ^ 2 := by
  let S := pauliProductAffectedTerms w p
  let d (j : ι) := kmsNorm ρ (pauliProduct (w j) * Y - Y * pauliProduct (w j))
  have hd (j : ι) : 0 ≤ d j := Real.sqrt_nonneg _
  have hnorm : kmsNorm ρ
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ≤
        ∑ j ∈ S, |J j| * d j := by
    rw [incidentHamiltonian_pauliProductHamiltonian]
    simp only [Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    refine (kmsNorm_sum_le_source ρ _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [kmsNorm_smul_source, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun j => |J j| * d j) (f := fun j => |J j|)
    (g := fun j => |J j| * d j ^ 2)
    (fun j _ => abs_nonneg (J j)) (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  have hs : 0 ≤ ∑ j ∈ S, |J j| * d j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hd j))
  have hv : 0 ≤ ∑ j ∈ S, |J j| * d j ^ 2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hkS : (∑ j ∈ S, |J j|) ≤ K :=
    (pauliProductAffectedTerms_strength_le w J p).trans (hK p.1)
  have hz0 : 0 ≤ kmsNorm ρ
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :=
    Real.sqrt_nonneg _
  have hprod := mul_nonneg (sub_nonneg.mpr hnorm) (add_nonneg hs hz0)
  have hsquare : kmsNorm ρ
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 ≤
        (∑ j ∈ S, |J j| * d j) ^ 2 := by
    nlinarith only [hprod]
  exact hsquare.trans (hcs.trans (mul_le_mul_of_nonneg_right hkS hv))

private theorem sharp_mul_word {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (A B : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    sharp ρ (A * B) = sharp ρ A * sharp ρ B := by
  unfold sharp
  symm
  calc
    _ = fourthRoot ρ * A * ((fourthRoot ρ)⁻¹ * fourthRoot ρ) * B * (fourthRoot ρ)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [fourthRoot_inv_mul hρ, mul_one]; simp only [Matrix.mul_assoc]

private theorem flat_mul_word {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (A B : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    flat ρ (A * B) = flat ρ A * flat ρ B := by
  unfold flat
  symm
  calc
    _ = (fourthRoot ρ)⁻¹ * A * (fourthRoot ρ * (fourthRoot ρ)⁻¹) * B * fourthRoot ρ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [fourthRoot_mul_inv hρ, mul_one]; simp only [Matrix.mul_assoc]

private theorem norm_sharp_list_prod_word {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hρ : ρ.PosDef) (L : List (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ A ∈ L, ‖sharp ρ A‖ ≤ M) : ‖sharp ρ L.prod‖ ≤ M ^ L.length := by
  revert hL
  induction L with
  | nil => intro _; simp [sharp, fourthRoot_mul_inv hρ]
  | cons A L ih =>
      intro hL
      rw [List.prod_cons, sharp_mul_word hρ, List.length_cons]
      calc
        _ ≤ ‖sharp ρ A‖ * ‖sharp ρ L.prod‖ := norm_mul_le _ _
        _ ≤ M * M ^ L.length := mul_le_mul (hL A (by simp))
          (ih (fun B hB => hL B (by simp [hB]))) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring

private theorem norm_flat_list_prod_word {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hρ : ρ.PosDef) (L : List (Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ A ∈ L, ‖flat ρ A‖ ≤ M) : ‖flat ρ L.prod‖ ≤ M ^ L.length := by
  revert hL
  induction L with
  | nil => intro _; simp [flat, fourthRoot_inv_mul hρ]
  | cons A L ih =>
      intro hL
      rw [List.prod_cons, flat_mul_word hρ, List.length_cons]
      calc
        _ ≤ ‖flat ρ A‖ * ‖flat ρ L.prod‖ := norm_mul_le _ _
        _ ≤ M * M ^ L.length := mul_le_mul (hL A (by simp))
          (ih (fun B hB => hL B (by simp [hB]))) (norm_nonneg _) hM
        _ = _ := by rw [pow_succ]; ring

/-- The actual weighted prefix and suffix each pay at most M^k. -/
theorem kmsNorm_pauliProduct_commutator_le_sum
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ≤
      (M ^ k) ^ 2 * ∑ r ∈ Finset.range L.length,
        kmsNorm ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]! * Y -
          Y * (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[r]!) := by
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hleft : ∀ r < (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).length,
      ‖sharp ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r).prod‖ ≤ M ^ k := by
    intro r _
    have hmem : ∀ A ∈ (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take r, ‖sharp ρ A‖ ≤ M := by
      intro A hA
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hA)
      exact hsharp p
    apply (norm_sharp_list_prod_word hρ _ M hM0 hmem).trans
    apply pow_le_pow_right₀ hM
    rw [List.length_take, List.length_map]
    exact (Nat.min_le_right _ _).trans hk
  have hright : ∀ r < (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).length,
      ‖flat ρ ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1)).prod‖ ≤ M ^ k := by
    intro r _
    have hmem : ∀ A ∈ (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop (r + 1), ‖flat ρ A‖ ≤ M := by
      intro A hA
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hA)
      exact hflat p
    apply (norm_flat_list_prod_word hρ _ M hM0 hmem).trans
    apply pow_le_pow_right₀ hM
    rw [List.length_drop, List.length_map]
    exact (Nat.sub_le _ _).trans hk
  simpa only [pauliProduct, List.length_map] using
    kmsNorm_list_prod_commutator_le_of_prefix_suffix_bound hρ
      (L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) Y (M ^ k) (pow_nonneg hM0 _) hleft hright

noncomputable def pauliSiteGradient (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (i : Fin n) : ℝ :=
  ∑ α : Fin 3, kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, α) * Y -
    Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (i, α)) ^ 2

theorem pauliSiteGradient_nonneg (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (i : Fin n) :
    0 ≤ pauliSiteGradient ρ Y i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A deliberately conservative word bound, with no global matrix-dimension cost. -/
theorem kmsNorm_pauliProduct_commutator_sq_le_support
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (L : List (Fin n × Fin 3)) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : L.length ≤ k)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((k : ℝ) ^ 2 * (M ^ k) ^ 4) * ∑ i ∈ pauliProductSupport L, pauliSiteGradient ρ Y i := by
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
  have hnorm := kmsNorm_pauliProduct_commutator_le_sum hρ L Y M hM k hk hsharp hflat
  change kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ≤
    (M ^ k) ^ 2 * ∑ r ∈ Finset.range L.length, d r at hnorm
  have hnorm0 : 0 ≤ kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) := Real.sqrt_nonneg _
  have hbound0 : 0 ≤ (M ^ k) ^ 2 * ∑ r ∈ Finset.range L.length, d r :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun r _ => hd r))
  have hprod := mul_nonneg (sub_nonneg.mpr hnorm) (add_nonneg hbound0 hnorm0)
  have hsquare : kmsNorm ρ (pauliProduct L * Y - Y * pauliProduct L) ^ 2 ≤
      ((M ^ k) ^ 2) ^ 2 * (∑ r ∈ Finset.range L.length, d r) ^ 2 := by nlinarith only [hprod]
  calc
    _ ≤ ((M ^ k) ^ 2) ^ 2 * (∑ r ∈ Finset.range L.length, d r) ^ 2 := hsquare
    _ ≤ ((M ^ k) ^ 2) ^ 2 * ((k : ℝ) ^ 2 * S) :=
      mul_le_mul_of_nonneg_left hcsFinal (sq_nonneg _)
    _ = _ := by dsimp only [S]; ring

/-- The support sum reverses to the same physical site's local coefficient strength. -/
theorem sum_pauliProductSupport_weights
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (d : Fin n → ℝ) :
    (∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), d i) =
      ∑ i, pauliProductLocalStrength w J i * d i := by
  have hs (j : ι) : (∑ i ∈ pauliProductSupport (w j), d i) =
      ∑ i : Fin n, if i ∈ pauliProductSupport (w j) then d i else 0 := by
    symm
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp_rw [hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [pauliProductLocalStrength, pauliProductIncidentTerms,
    Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The total original-axis incident gradient, from actual words and finite counting. -/
theorem pauliProduct_incidentGradient_le_of_multipliers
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
      (2 * (k : ℝ) ^ 3 * K ^ 2 * (M ^ k) ^ 4) *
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
  have hc : 0 ≤ (k : ℝ) ^ 2 * (M ^ k) ^ 4 :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hword : (∑ j, v j) ≤ ((k : ℝ) ^ 2 * (M ^ k) ^ 4) *
      (K * ∑ i, pauliSiteGradient ρ Y i) := by
    calc
      _ ≤ ∑ j, |J j| * (((k : ℝ) ^ 2 * (M ^ k) ^ 4) *
          ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (kmsNorm_pauliProduct_commutator_sq_le_support hρ (w j) Y M hM k (hk j) hsharp hflat)
          (abs_nonneg (J j))
      _ = ((k : ℝ) ^ 2 * (M ^ k) ^ 4) *
          ∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsupport hc
  calc
    _ ≤ K * (2 * (k : ℝ) * ∑ j, v j) := hstart
    _ ≤ K * (2 * (k : ℝ) * (((k : ℝ) ^ 2 * (M ^ k) ^ 4) *
        (K * ∑ i, pauliSiteGradient ρ Y i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hword
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hK0
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [pauliSiteGradient]
      ring

/-- Explicit size-independent coefficient, deliberately coarser than the analytic bound. -/
noncomputable def pauliProductIncidenceConstant (β K : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 3 * K ^ 2 * (Real.exp (|β| * K / 2) ^ k) ^ 4

theorem pauliProductIncidenceConstant_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ pauliProductIncidenceConstant β K k := by
  unfold pauliProductIncidenceConstant
  positivity

/-- The actual complete physical incidence estimate has no external hinc or matrix-sign premise. -/
theorem physicalPauliIncidentGradient_le_pauliProductHamiltonian
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk : ∀ j, (w j).length ≤ k)
    (hpair : ∀ j l, Commute (pauliProduct (w j)) (pauliProduct (w l)))
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      pauliProductIncidenceConstant β K k *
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
  exact pauliProduct_incidentGradient_le_of_multipliers w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    Y K M hK0 hM k hk hK hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian

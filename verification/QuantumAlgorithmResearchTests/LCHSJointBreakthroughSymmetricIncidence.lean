module

public import QuantumAlgorithmResearch.Concepts.GraphDecomposition.SymmetricIncidenceCommutatorBudget
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Finset.Disjoint

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The actual Simpson-averaged matrix generators have a volume-linear cubic
commutator budget for the symmetric correction product. The supplied local
incidence and second support moment bounds are those of the correction
generator expansion. -/
theorem actual_simpson_nested_commutator_budget {I J V : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq V]
    (s : Finset J) (tag : J → Finset V) (B : J → ℝ → Matrix I I ℂ)
    (a h J₀ C N x : ℝ)
    (hcomm : ∀ i j, Disjoint (tag i) (tag j) → ∀ t u, Commute (B i t) (B j u)) :
    let A := fun j => (1 / 6 : ℝ) • B j a + (2 / 3 : ℝ) • B j (a + h / 2) +
      (1 / 6 : ℝ) • B j (a + h)
    (∀ v, (∑ j ∈ s, if v ∈ tag j then ‖A j‖ else 0) ≤ J₀ * x ^ 2) →
    (∑ j ∈ s, ‖A j‖ * ((tag j).card : ℝ) ^ 2) ≤ C * N * x ^ 2 →
    (∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, ‖⁅A i, ⁅A j, A k⁆⁆‖) ≤
      8 * J₀ ^ 2 * C * N * x ^ 6 := by
  classical
  intro A hinc hmoment
  let q (j i : J) : ℝ := if Disjoint (tag j) (tag i) then 0 else 1
  have hq (j i : J) : 0 ≤ q j i := by
    dsimp only [q]
    split <;> norm_num
  have hsym (j i : J) : q j i = q i j := by
    simp only [q, disjoint_comm]
  have hsmall (i j : J) (hij : q i j < 1) : Commute (A i) (A j) := by
    have hd : Disjoint (tag i) (tag j) := by
      by_contra hn
      exact (lt_irrefl (1 : ℝ)) (by simpa only [q, ite_eq_right hn] using hij)
    have ht (t : ℝ) : Commute (B i t) (A j) :=
      (((hcomm i j hd t a).smul_right (1 / 6 : ℝ)).add_right
        ((hcomm i j hd t (a + h / 2)).smul_right (2 / 3 : ℝ))).add_right
        ((hcomm i j hd t (a + h)).smul_right (1 / 6 : ℝ))
    exact (((ht a).smul_left (1 / 6 : ℝ)).add_left
      ((ht (a + h / 2)).smul_left (2 / 3 : ℝ))).add_left
      ((ht (a + h)).smul_left (1 / 6 : ℝ))
  have hcharge (j i : J) :
      q j i * ‖A i‖ ≤ ∑ v ∈ tag j, if v ∈ tag i then ‖A i‖ else 0 := by
    have hn (v : V) : 0 ≤ if v ∈ tag i then ‖A i‖ else 0 := by
      split
      · exact norm_nonneg _
      · exact le_rfl
    by_cases hd : Disjoint (tag j) (tag i)
    · simpa only [q, ite_eq_left hd, zero_mul] using Finset.sum_nonneg (fun v _ => hn v)
    · obtain ⟨v, hvj, hvi⟩ := Finset.not_disjoint_iff.mp hd
      simpa only [q, ite_eq_right hd, one_mul, ite_eq_left hvi] using
        (Finset.single_le_sum (fun v _ => hn v) hvj :
          (if v ∈ tag i then ‖A i‖ else 0) ≤ ∑ w ∈ tag j, if w ∈ tag i then ‖A i‖ else 0)
  have hrow (j : J) : (∑ i ∈ s, q j i * ‖A i‖) ≤ (J₀ * x ^ 2) * ((tag j).card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, ∑ v ∈ tag j, if v ∈ tag i then ‖A i‖ else 0 :=
        Finset.sum_le_sum fun i _ => hcharge j i
      _ = ∑ v ∈ tag j, ∑ i ∈ s, if v ∈ tag i then ‖A i‖ else 0 := Finset.sum_comm
      _ ≤ ∑ _v ∈ tag j, J₀ * x ^ 2 := Finset.sum_le_sum fun v _ => hinc v
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain := norm_nested_sum_le_of_overlap_rows s A q hq hsym hsmall
  have hsums :
      (∑ j ∈ s, ‖A j‖ * (∑ i ∈ s, q j i * ‖A i‖) ^ 2) ≤
        (J₀ * x ^ 2) ^ 2 * (∑ j ∈ s, ‖A j‖ * ((tag j).card : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ ‖A j‖ * ((J₀ * x ^ 2) * ((tag j).card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hq j i) (norm_nonneg _))
            (hrow j) 2) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ 8 * ∑ j ∈ s, ‖A j‖ * (∑ i ∈ s, q j i * ‖A i‖) ^ 2 := hmain
    _ ≤ 8 * ((J₀ * x ^ 2) ^ 2 * (C * N * x ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hsums.trans (mul_le_mul_of_nonneg_left hmoment (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough

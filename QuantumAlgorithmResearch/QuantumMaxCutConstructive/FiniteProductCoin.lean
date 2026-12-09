import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteBinaryCoin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
set_option backward.isDefEq.respectTransparency false
/-! # Product coin errors without a dimension-exponential loss

Finite product weights sum to one. Their L1 error is at most the number of
vertices times the one-coin L1 error. This controls averages of physical
energies without using a dimension-dependent matrix norm bound.
-/

set_option autoImplicit false
open scoped BigOperators

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteProductCoin

def weight (p : ℝ) (label : Fin 2) : ℝ := if label = 0 then p else 1 - p

theorem weight_sum (p : ℝ) : ∑ label : Fin 2, weight p label = 1 := by
  norm_num [weight, Fin.sum_univ_two]

theorem weight_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (label : Fin 2) :
    0 ≤ weight p label := by
  unfold weight
  split_ifs <;> linarith

theorem sum_prod_functions {V A R : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [CommSemiring R] (f : V → A → R) :
    (∑ labels : V → A, ∏ v : V, f v (labels v)) = ∏ v : V, ∑ a : A, f v a := by
  have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset A)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

def productWeight (n : ℕ) (p : ℝ) (labels : Fin n → Fin 2) : ℝ :=
  ∏ v : Fin n, weight p (labels v)

theorem productWeight_sum (n : ℕ) (p : ℝ) :
    ∑ labels : Fin n → Fin 2, productWeight n p labels = 1 := by
  change (∑ labels : Fin n → Fin 2, ∏ v : Fin n, weight p (labels v)) = 1
  rw [sum_prod_functions]
  simp only [weight_sum, Finset.prod_const_one]

theorem productWeight_nonneg (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (labels : Fin n → Fin 2) : 0 ≤ productWeight n p labels :=
  Finset.prod_nonneg fun v _ => weight_nonneg p hp hp1 (labels v)

theorem weight_l1 (p q : ℝ) :
    ∑ label : Fin 2, |weight p label - weight q label| = 2 * |p - q| := by
  norm_num [weight, Fin.sum_univ_two]
  rw [abs_sub_comm q p]
  ring

/-- The normalization of the other coordinates prevents an exponential loss. -/
theorem productWeight_l1 (n : ℕ) (p q : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ labels : Fin n → Fin 2, |productWeight n p labels - productWeight n q labels|) ≤
      2 * (n : ℝ) * |p - q| := by
  induction n with
  | zero => simp [productWeight]
  | succ n ih =>
    have hsplit : (∑ labels : Fin (n + 1) → Fin 2,
        |productWeight (n + 1) p labels - productWeight (n + 1) q labels|) =
        ∑ label : Fin 2, ∑ tail : Fin n → Fin 2,
          |weight p label * productWeight n p tail - weight q label * productWeight n q tail| := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp]
      simp only [Fintype.sum_prod_type, productWeight, Fin.prod_univ_succ,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    have hone (label : Fin 2) (tail : Fin n → Fin 2) :
        |weight p label * productWeight n p tail - weight q label * productWeight n q tail| ≤
          weight p label * |productWeight n p tail - productWeight n q tail| +
            |weight p label - weight q label| * productWeight n q tail := by
      have he : weight p label * productWeight n p tail - weight q label * productWeight n q tail =
          weight p label * (productWeight n p tail - productWeight n q tail) +
            (weight p label - weight q label) * productWeight n q tail := by ring
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (weight_nonneg p hp hp1 label),
        abs_of_nonneg (productWeight_nonneg n q hq hq1 tail)]
    have hsum := Finset.sum_le_sum (fun label (_ : label ∈ (Finset.univ : Finset (Fin 2))) =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Fin 2))) (fun tail _ => hone label tail))
    have hfactor : (∑ label : Fin 2, ∑ tail : Fin n → Fin 2,
        (weight p label * |productWeight n p tail - productWeight n q tail| +
          |weight p label - weight q label| * productWeight n q tail)) =
        (∑ label : Fin 2, weight p label) *
          (∑ tail : Fin n → Fin 2, |productWeight n p tail - productWeight n q tail|) +
        (∑ label : Fin 2, |weight p label - weight q label|) *
          (∑ tail : Fin n → Fin 2, productWeight n q tail) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor, weight_sum, productWeight_sum, one_mul, mul_one, weight_l1] at hsum
    push_cast
    nlinarith

/-- A bounded physical energy observable can be transported between the two
product laws. The bound depends linearly on vertex count. -/
theorem product_expectation_error (n : ℕ) (p q W : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (energy : (Fin n → Fin 2) → ℝ) (he : ∀ labels, 0 ≤ energy labels)
    (heW : ∀ labels, energy labels ≤ W) :
    |(∑ labels, productWeight n p labels * energy labels) -
      (∑ labels, productWeight n q labels * energy labels)| ≤
        2 * (n : ℝ) * |p - q| * W := by
  have hW : 0 ≤ W := (he (fun _ => 0)).trans (heW (fun _ => 0))
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul, abs_of_nonneg (he _)]
  calc
    _ ≤ ∑ labels, |productWeight n p labels - productWeight n q labels| * W :=
      Finset.sum_le_sum fun labels _ => mul_le_mul_of_nonneg_left (heW labels) (abs_nonneg _)
    _ = (∑ labels, |productWeight n p labels - productWeight n q labels|) * W :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (productWeight_l1 n p q hp hp1 hq hq1) hW

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteProductCoin

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexModel
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Positivity

/-! # A certificate derived from accepted finite rational input

The variance identity proves the deflation formula directly from the actual
coefficient array.  No root certificate or unknown spectral factor is assumed.
The lower bound is the literal `(0,1)` summand, and the upper bound uses only
the triangle inequality for finite geometric sums.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem norm_sq_coordinates (w : ℂ) :
    ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem weighted_square_difference {ι : Type*} [Fintype ι]
    (a x : ι → ℝ) (ha : (∑ i, a i) = 1) :
    (∑ i, ∑ j, a i * a j * (x i - x j) ^ 2) =
      2 * ((∑ i, a i * x i ^ 2) - (∑ i, a i * x i) ^ 2) := by
  classical
  calc
    (∑ i, ∑ j, a i * a j * (x i - x j) ^ 2) =
        ∑ i, ∑ j, ((a i * x i ^ 2) * a j + a i * (a j * x j ^ 2) -
          (2 * (a i * x i)) * (a j * x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, a i * x i ^ 2) * (∑ j, a j) +
        (∑ i, a i) * (∑ j, a j * x j ^ 2) -
        2 * (∑ i, a i * x i) * (∑ j, a j * x j) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 2 * ((∑ i, a i * x i ^ 2) - (∑ i, a i * x i) ^ 2) := by
      rw [ha]
      ring

private theorem circle_weighted_double_variance {m : ℕ}
    (a : Fin m → ℝ) (u : Fin m → ℂ) (ha : (∑ i, a i) = 1)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∑ i, ∑ j, a i * a j * ‖u i - u j‖ ^ 2) =
      2 * (1 - ‖∑ i, (a i : ℂ) * u i‖ ^ 2) := by
  classical
  have hd (i j : Fin m) : ‖u i - u j‖ ^ 2 =
      ((u i).re - (u j).re) ^ 2 + ((u i).im - (u j).im) ^ 2 := by
    rw [norm_sq_coordinates]
    simp only [Complex.sub_re, Complex.sub_im]
  have hs : (∑ i, a i * (u i).re ^ 2) + (∑ i, a i * (u i).im ^ 2) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (a i * (u i).re ^ 2 + a i * (u i).im ^ 2)) =
          ∑ i, a i * ‖u i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_sq_coordinates]
        ring
      _ = 1 := by simp [hu, ha]
  have hn : ‖∑ i, (a i : ℂ) * u i‖ ^ 2 =
      (∑ i, a i * (u i).re) ^ 2 + (∑ i, a i * (u i).im) ^ 2 := by
    rw [norm_sq_coordinates]
    simp
  simp_rw [hd, mul_add, Finset.sum_add_distrib]
  rw [weighted_square_difference a (fun i => (u i).re) ha,
    weighted_square_difference a (fun i => (u i).im) ha, hn]
  linarith

private theorem symmetric_double_sum {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
      2 * (∑ i, ∑ j, if i.val < j.val then f i j else 0) := by
  classical
  have he (i j : Fin m) : f i j =
      (if i.val < j.val then f i j else 0) +
      (if j.val < i.val then f j i else 0) := by
    by_cases hij : i.val < j.val
    · simp [hij, Nat.not_lt_of_ge hij.le]
    · by_cases hji : j.val < i.val
      · simp only [ite_eq_right hij, ite_eq_left hji, zero_add]
        exact hsymm i j
      · have hij' : i = j := Fin.ext (by omega)
        subst j
        simp [hdiag]
  have hswap : (∑ i, ∑ j, if j.val < i.val then f j i else 0) =
      ∑ i, ∑ j, if i.val < j.val then f i j else 0 := by
    rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j, f i j) =
        ∑ i, ∑ j, ((if i.val < j.val then f i j else 0) +
          (if j.val < i.val then f j i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => he i j)
    _ = (∑ i, ∑ j, if i.val < j.val then f i j else 0) +
        (∑ i, ∑ j, if j.val < i.val then f j i else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i, ∑ j, if i.val < j.val then f i j else 0) := by
      rw [hswap]
      ring

private theorem circle_weighted_variance {m : ℕ}
    (a : Fin m → ℝ) (u : Fin m → ℂ) (ha : (∑ i, a i) = 1)
    (hu : ∀ i, ‖u i‖ = 1) :
    1 - ‖∑ i, (a i : ℂ) * u i‖ ^ 2 =
      ∑ i, ∑ j, if i.val < j.val then a i * a j * ‖u i - u j‖ ^ 2 else 0 := by
  have hv := circle_weighted_double_variance a u ha hu
  have hs := symmetric_double_sum (fun i j => a i * a j * ‖u i - u j‖ ^ 2)
    (by intro i j; rw [norm_sub_rev]; ring) (by intro i; simp)
  linarith

private theorem geometric_difference_sq (z : ℂ) (hz : ‖z‖ = 1)
    (i j : ℕ) (hij : i ≤ j) :
    ‖z ^ i - z ^ j‖ ^ 2 =
      ‖z - 1‖ ^ 2 * ‖∑ k ∈ Finset.range (j - i), z ^ k‖ ^ 2 := by
  have he : z ^ j - z ^ i =
      z ^ i * ((z - 1) * ∑ k ∈ Finset.range (j - i), z ^ k) := by
    rw [mul_geom_sum, mul_sub, ← pow_add, Nat.add_sub_of_le hij]
    simp
  rw [norm_sub_rev, he]
  simp [norm_pow, hz, mul_pow]

private theorem convex_input_eval {n : ℕ} (p : Fin (n + 2) → ℚ) (z : ℂ) :
    (convexInput p).eval z = ∑ i, ((p i : ℝ) : ℂ) * z ^ i.val := by
  simp [convexInput, Polynomial.eval_finsetSum]

private theorem convex_profile_identity {n : ℕ} (p : Fin (n + 2) → ℚ)
    (hp : (∑ i, p i) = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(convexInput p).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * convexProfile p z = 1 := by
  classical
  have hpr : (∑ i, (p i : ℝ)) = 1 := by exact_mod_cast hp
  have hv := circle_weighted_variance (fun i => (p i : ℝ))
    (fun i => z ^ i.val) hpr (by intro i; simp [norm_pow, hz])
  rw [← convex_input_eval] at hv
  have hf : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      if i.val < j.val then (p i : ℝ) * (p j : ℝ) * ‖z ^ i.val - z ^ j.val‖ ^ 2
      else 0) = ‖z - 1‖ ^ 2 * convexProfile p z := by
    unfold convexProfile
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val
    · rw [ite_eq_left hij, ite_eq_left hij, geometric_difference_sq z hz i.val j.val hij.le]
      ring
    · simp [hij]
  rw [hf] at hv
  linarith

private theorem convex_profile_at_one {n : ℕ} (p : Fin (n + 2) → ℚ) :
    convexProfile p 1 = (convexBudget p : ℝ) := by
  classical
  unfold convexProfile convexBudget
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

private theorem convex_profile_bounds {n : ℕ} (p : Fin (n + 2) → ℚ)
    (hp : ∀ i, 0 ≤ p i) (z : ℂ) (hz : ‖z‖ = 1) :
    (p 0 : ℝ) * (p 1 : ℝ) ≤ convexProfile p z ∧
      convexProfile p z ≤ (convexBudget p : ℝ) := by
  classical
  have hpr (i : Fin (n + 2)) : (0 : ℝ) ≤ p i := by exact_mod_cast hp i
  let f : Fin (n + 2) → Fin (n + 2) → ℝ := fun i j =>
    if i.val < j.val then
      (p i : ℝ) * (p j : ℝ) * ‖∑ k ∈ Finset.range (j.val - i.val), z ^ k‖ ^ 2 else 0
  have hf (i j : Fin (n + 2)) : 0 ≤ f i j := by
    dsimp [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hpr i) (hpr j)) (sq_nonneg _)
    · exact le_rfl
  constructor
  · have h1 := Finset.single_le_sum (f := f 0)
      (fun j _ => hf 0 j) (Finset.mem_univ (1 : Fin (n + 2)))
    have h0 := Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => hf i j))
      (Finset.mem_univ (0 : Fin (n + 2)))
    have hh : f 0 1 = (p 0 : ℝ) * (p 1 : ℝ) := by simp [f]
    change (p 0 : ℝ) * (p 1 : ℝ) ≤ ∑ i, ∑ j, f i j
    rw [hh] at h1
    exact h1.trans h0
  · unfold convexProfile convexBudget
    push_cast
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i.val < j.val
    · simp only [ite_eq_left hij]
      push_cast
      have hg : ‖∑ k ∈ Finset.range (j.val - i.val), z ^ k‖ ≤
          (j.val - i.val : ℕ) := by
        calc
          ‖∑ k ∈ Finset.range (j.val - i.val), z ^ k‖ ≤
              ∑ k ∈ Finset.range (j.val - i.val), ‖z ^ k‖ := norm_sum_le _ _
          _ = (j.val - i.val : ℕ) := by simp [norm_pow, hz]
      have hg2 : ‖∑ k ∈ Finset.range (j.val - i.val), z ^ k‖ ^ 2 ≤
          ((j.val - i.val : ℕ) : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (∑ k ∈ Finset.range (j.val - i.val), z ^ k),
          (show (0 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) from Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hg2 (mul_nonneg (hpr i) (hpr j))
    · simp [hij]

/-- Accepted exact rational coefficients yield the actual locator, strict positive
profile, global deflation formula, and the unique circle saturation point. -/
theorem convex_input_certificate (n : ℕ) (p : Fin (n + 2) → ℚ)
    (haccept : convexAccept p = true) :
    convexRootLocator p = some 1 ∧
    (convexInput p).natDegree ≤ n + 1 ∧
    (0 : ℝ) < (p 0 : ℝ) * (p 1 : ℝ) ∧
    convexProfile p 1 = (convexBudget p : ℝ) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      (p 0 : ℝ) * (p 1 : ℝ) ≤ convexProfile p z ∧
      convexProfile p z ≤ (convexBudget p : ℝ) ∧
      ‖(convexInput p).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * convexProfile p z = 1 ∧
      ‖(convexInput p).eval z‖ ≤ 1 ∧
      (‖(convexInput p).eval z‖ = 1 ↔ z = 1) := by
  classical
  have ha : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < p 0 ∧ 0 < p 1 := by
    exact of_decide_eq_true haccept
  rcases ha with ⟨hp, hsum, hp0, hp1⟩
  have hp0r : (0 : ℝ) < p 0 := by exact_mod_cast hp0
  have hp1r : (0 : ℝ) < p 1 := by exact_mod_cast hp1
  have hk : (0 : ℝ) < (p 0 : ℝ) * (p 1 : ℝ) := mul_pos hp0r hp1r
  refine ⟨?_, ?_, hk, convex_profile_at_one p, ?_⟩
  · simp [convexRootLocator, haccept]
  · unfold convexInput
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_X_pow_le (p i : ℂ) i.val).trans (by omega)
  · intro z hz
    obtain ⟨hlo, hhi⟩ := convex_profile_bounds p hp z hz
    have hid := convex_profile_identity p hsum z hz
    have hpos : 0 < convexProfile p z := hk.trans_le hlo
    have hdef : 0 ≤ ‖z - 1‖ ^ 2 * convexProfile p z :=
      mul_nonneg (sq_nonneg _) hpos.le
    have hnorm : ‖(convexInput p).eval z‖ ≤ 1 := by
      nlinarith [norm_nonneg ((convexInput p).eval z)]
    refine ⟨hlo, hhi, hid, hnorm, ?_⟩
    constructor
    · intro he
      have hzero : ‖z - 1‖ ^ 2 * convexProfile p z = 0 := by
        rw [he] at hid
        linarith
      have hsquare : ‖z - 1‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_right hpos.ne'
      have hnormzero : ‖z - 1‖ = 0 := by nlinarith [norm_nonneg (z - 1)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)
    · intro he
      subst z
      have hsquare : ‖(convexInput p).eval 1‖ ^ 2 = 1 := by simpa using hid
      nlinarith [norm_nonneg ((convexInput p).eval 1)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

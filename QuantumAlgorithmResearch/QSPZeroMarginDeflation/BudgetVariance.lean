module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexModel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The actual convex profile budget is an index variance

The finite pair sum defining `convexBudget` equals the second index moment
minus the squared first moment.  The index lies in `[0,n+1]`, so the classical
Bhatia--Davis and Popoviciu inequalities give the two upper bounds below.
These statements concern the actual accepted coefficient array; they do not
assume a spectral factor or an FFT output and do not assert a bit-time bound.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private theorem budget_weighted_square_difference {ι : Type*} [Fintype ι]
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

private theorem budget_symmetric_double_sum {m : ℕ} (f : Fin m → Fin m → ℝ)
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

/-- The complete G15 contract: the literal profile budget is the index
variance and satisfies its Bhatia--Davis and Popoviciu upper bounds. -/
theorem convex_budget_variance (n : ℕ) (p : Fin (n + 2) → ℚ)
    (ha : convexAccept p = true) :
    let μ : ℝ := ∑ i, (p i : ℝ) * (i.val : ℝ)
    (convexBudget p : ℝ) = (∑ i, (p i : ℝ) * (i.val : ℝ) ^ 2) - μ ^ 2 ∧
    (convexBudget p : ℝ) ≤ μ * (((n + 1 : ℕ) : ℝ) - μ) ∧
    (convexBudget p : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) / 4 := by
  classical
  dsimp only
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  let μ : ℝ := ∑ i, (p i : ℝ) * (i.val : ℝ)
  let S : ℝ := ∑ i, (p i : ℝ) * (i.val : ℝ) ^ 2
  change (convexBudget p : ℝ) = S - μ ^ 2 ∧
    (convexBudget p : ℝ) ≤ μ * (d - μ) ∧
    (convexBudget p : ℝ) ≤ d ^ 2 / 4
  have ha' : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < p 0 ∧ 0 < p 1 :=
    of_decide_eq_true ha
  have hpr (i : Fin (n + 2)) : (0 : ℝ) ≤ p i := by
    exact_mod_cast ha'.1 i
  have hsum : (∑ i, (p i : ℝ)) = 1 := by
    exact_mod_cast ha'.2.1
  have hb : (convexBudget p : ℝ) =
      ∑ i, ∑ j, if i.val < j.val then
        (p i : ℝ) * (p j : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 else 0 := by
    unfold convexBudget
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val
    · simp only [ite_eq_left hij]
      push_cast
      rw [Nat.cast_sub hij.le]
      ring
    · simp [hij]
  have hv := budget_weighted_square_difference (fun i => (p i : ℝ))
    (fun i => (i.val : ℝ)) hsum
  have hs := budget_symmetric_double_sum
    (fun i j => (p i : ℝ) * (p j : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) ^ 2)
    (by intro i j; ring) (by intro i; simp)
  rw [← hb] at hs
  have heq : (convexBudget p : ℝ) = S - μ ^ 2 := by
    dsimp only [S, μ]
    linarith
  have hterm (i : Fin (n + 2)) :
      (p i : ℝ) * (i.val : ℝ) ^ 2 ≤ d * ((p i : ℝ) * (i.val : ℝ)) := by
    have hid : (i.val : ℝ) ≤ d := by
      dsimp only [d]
      exact_mod_cast (show i.val ≤ n + 1 from by omega)
    have hh := mul_nonneg (hpr i)
      (mul_nonneg (Nat.cast_nonneg i.val : (0 : ℝ) ≤ (i.val : ℝ))
        (sub_nonneg.mpr hid))
    nlinarith
  have hsecond : S ≤ d * μ := by
    dsimp only [S, μ]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  refine ⟨heq, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (μ - d / 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

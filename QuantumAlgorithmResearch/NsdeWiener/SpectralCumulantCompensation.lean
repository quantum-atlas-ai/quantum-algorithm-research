module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Positive three-point compensation for spectral compression

Ordered eigenvalue losses control the third cumulant by the second
and fourth. This makes the centered scalar correction a positive law.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The second, third and fourth trace differences of two ordered
nonnegative spectra satisfy the moment inequality required for a
positive independent compensator. -/
public theorem spectral_trace_loss_sq_le
    {I : Type*} [Fintype I] (large small : I → ℝ)
    (hSmall : ∀ i, 0 ≤ small i) (hOrder : ∀ i, small i ≤ large i) :
    8 * (∑ i, (large i ^ 3 - small i ^ 3)) ^ 2 ≤
      9 * (∑ i, (large i ^ 2 - small i ^ 2)) * ∑ i, (large i ^ 4 - small i ^ 4) := by
  have hLoss (i : I) (k : ℕ) : 0 ≤ large i ^ k - small i ^ k :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hSmall i) (hOrder i) k)
  have hPoint (i : I) :
      (large i ^ 3 - small i ^ 3) ^ 2 ≤
        (large i ^ 2 - small i ^ 2) * ((9 / 8) * (large i ^ 4 - small i ^ 4)) := by
    have hLarge : 0 ≤ large i := (hSmall i).trans (hOrder i)
    have hFactor : 0 ≤ (large i - small i) ^ 4 *
        (large i ^ 2 + 4 * large i * small i + small i ^ 2) := by
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (hOrder i)) _) <|
        add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hLarge) (hSmall i))) (sq_nonneg _)
    nlinarith only [hFactor]
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I)
    (r := fun i => large i ^ 3 - small i ^ 3)
    (f := fun i => large i ^ 2 - small i ^ 2)
    (g := fun i => (9 / 8) * (large i ^ 4 - small i ^ 4))
    (fun i _ => hLoss i 2)
    (fun i _ => mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) (hLoss i 4))
    (fun i _ => hPoint i)
  rw [← Finset.mul_sum] at hCS
  nlinarith only [hCS]

/-- The ordinary fourth moment converted from the missing second and
fourth cumulants has a strict feasibility margin when variance is
positive. -/
public theorem spectral_compensation_fourth_slack
    (d2 d3 d4 : ℝ) (hPositive : 0 < d2)
    (hTrace : 8 * d3 ^ 2 ≤ 9 * d2 * d4) :
    12 * d4 + 8 * d2 ^ 2 ≤
      (48 * d4 + 12 * d2 ^ 2) - (2 * d2) ^ 2 - (8 * d3) ^ 2 / (2 * d2) := by
  have hRatio : (8 * d3) ^ 2 / (2 * d2) ≤ 36 * d4 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hPositive)).2
    nlinarith only [hTrace]
  nlinarith only [hRatio]

/-- A feasible centered scalar moment triple with positive variance
has two nonzero nodes whose difference and product realize its third
and fourth moments. -/
public theorem centered_compensation_nodes
    (variance third fourth : ℝ) (hVariance : 0 < variance)
    (hFourth : variance ^ 2 + third ^ 2 / variance ≤ fourth) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ variance ≤ a * b ∧
      variance * (a - b) = third ∧ variance * ((a - b) ^ 2 + a * b) = fourth := by
  let d := third / variance
  let p := fourth / variance - d ^ 2
  have hRatio : variance * d ^ 2 = third ^ 2 / variance := by
    dsimp only [d]
    field_simp [hVariance.ne'] <;> ring
  have hp : variance ≤ p := by
    have hDiv : variance + d ^ 2 ≤ fourth / variance := by
      apply (le_div_iff₀ hVariance).2
      nlinarith only [hFourth, hRatio]
    dsimp only [p]
    linarith only [hDiv]
  let root := Real.sqrt (d ^ 2 + 4 * p)
  have hSquare : root ^ 2 = d ^ 2 + 4 * p :=
    Real.sq_sqrt (by nlinarith only [sq_nonneg d, hp, hVariance])
  have hRoot : |d| < root := by
    by_contra h
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg (d ^ 2 + 4 * p)) (le_of_not_gt h) 2
    rw [sq_abs] at hSq
    nlinarith only [hSq, hSquare, hp, hVariance]
  let a := (root + d) / 2
  let b := (root - d) / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith only [hRoot, neg_abs_le d]
  have hb : 0 < b := by
    dsimp only [b]
    linarith only [hRoot, le_abs_self d]
  have hDiff : a - b = d := by dsimp only [a, b]; ring
  have hProd : a * b = p := by dsimp only [a, b]; nlinarith only [hSquare]
  refine ⟨a, b, ha, hb, hProd.symm ▸ hp, ?_, ?_⟩
  · rw [hDiff]
    dsimp only [d]
    field_simp [hVariance.ne']
  · rw [hDiff, hProd]
    dsimp only [p]
    field_simp [hVariance.ne'] <;> ring

/-- The explicit probabilities at the two nonzero nodes and at zero
are nonnegative and realize the required centered second, third,
and fourth moments. -/
public theorem centered_compensation_three_atoms
    (a b variance : ℝ) (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ variance)
    (hMass : variance ≤ a * b) :
    let wp := variance / (a * (a + b))
    let wm := variance / (b * (a + b))
    let wz := 1 - variance / (a * b)
    0 ≤ wp ∧ 0 ≤ wm ∧ 0 ≤ wz ∧ wp + wm + wz = 1 ∧
      wp * a + wm * (-b) = 0 ∧
      wp * a ^ 2 + wm * (-b) ^ 2 = variance ∧
      wp * a ^ 3 + wm * (-b) ^ 3 = variance * (a - b) ∧
      wp * a ^ 4 + wm * (-b) ^ 4 = variance * ((a - b) ^ 2 + a * b) := by
  dsimp only
  have hab : 0 < a + b := add_pos ha hb
  have hz : 0 ≤ 1 - variance / (a * b) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos ha hb)).2
    simpa only [one_mul] using hMass
  refine ⟨div_nonneg hv (mul_nonneg ha.le hab.le), div_nonneg hv (mul_nonneg hb.le hab.le),
    hz, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [ha.ne', hb.ne', hab.ne'] <;> ring

end QuantumAlgorithmResearch.NsdeWiener

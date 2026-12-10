module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Oracle interfaces for the sparse Carleman lift

Slot tags keep distinct tensor insertions orthogonal until their final sum.
The output density also detects an ambiguity in preparations specified only
up to the sign of the physical initial vector.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Matching row and column address labels before summing over the slot
keeps contributions from repeated physical edges and excludes cross terms. -/
public theorem tagged_sparse_slot_overlap
    {T O I : Type*} [Fintype T] [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I]
    (a : ℝ) (slotEntry : T → O → I → ℝ) (o : O) (i : I) :
    (∑ t, ∑ row, ∑ col,
      (if row = o then a else 0) *
        (if col = i then a * slotEntry t row col else 0)) =
      a ^ 2 * ∑ t, slotEntry t o i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hcol (row : O) :
      (∑ col, (if row = o then a else 0) *
        (if col = i then a * slotEntry t row col else 0)) =
        (if row = o then a else 0) * (a * slotEntry t row i) := by
    rw [← Finset.mul_sum, Fintype.sum_ite_eq']
  calc
    _ = ∑ row, (if row = o then a * (a * slotEntry t row i) else 0) := by
      apply Finset.sum_congr rfl
      intro row _
      rw [hcol]
      by_cases h : row = o <;> simp [h]
    _ = _ := by rw [Fintype.sum_ite_eq', pow_two, mul_assoc]

/-- The real off-diagonal density entry of a normalized three-coordinate
state. The quotient uses the usual Lean convention at the zero vector. -/
public noncomputable def normalizedRealCross (x y z : ℝ) : ℝ :=
  x * y / (x ^ 2 + y ^ 2 + z ^ 2)

/-- A global sign of the vector gives the same off-diagonal density entry. -/
public theorem normalized_real_cross_global_sign (x y z : ℝ) :
    normalizedRealCross (-x) (-y) (-z) = normalizedRealCross x y z := by
  simp only [normalizedRealCross, neg_mul_neg, neg_sq]

/-- If both participating coordinates are positive, changing only the sign
of the first coordinate strictly changes the normalized density entry.
The common third coordinate can contain an arbitrary noisy path value. -/
public theorem normalized_real_cross_opposite_first
    {x y : ℝ} (z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    normalizedRealCross (-x) y z < normalizedRealCross x y z := by
  unfold normalizedRealCross
  rw [neg_sq]
  have hnum : -x * y < x * y := by nlinarith only [mul_pos hx hy]
  exact div_lt_div_of_pos_right hnum (by positivity)

end QuantumAlgorithmResearch.NsdeWiener

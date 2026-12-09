import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
/-!
# Actual stencil action on an arbitrary periodic Q1 grid

The identities unfold the original assembled matrices, including coincident
neighbors on the one- and two-node grids. No spectral premise is assumed.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- Actual mass-matrix action, with both periodic neighbors counted. -/
theorem q1_grid_mass_apply {N : ℕ} [NeZero N] (v : Fin N → ℂ) (i : Fin N) :
    (q1GridMass N *ᵥ v) i =
      (4 * v i + v (q1Next i) + v (q1Prev i)) / (6 * (N : ℂ)) := by
  have hn (j : Fin N) : j.val = (i.val + 1) % N ↔ j = q1Next i := by
    change j.val = (q1Next i).val ↔ j = q1Next i
    exact Fin.val_eq_val _ _
  have hp (j : Fin N) : j.val = (i.val + N - 1) % N ↔ j = q1Prev i := by
    change j.val = (q1Prev i).val ↔ j = q1Prev i
    exact Fin.val_eq_val _ _
  simp [q1GridMass, Matrix.mulVec, dotProduct, hn, hp, Fin.val_eq_val,
    div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Actual stiffness action, without a distinct-neighbor hypothesis. -/
theorem q1_grid_stiffness_apply {N : ℕ} [NeZero N] (v : Fin N → ℂ) (i : Fin N) :
    (q1GridStiffness N *ᵥ v) i =
      (N : ℂ) * (2 * v i - v (q1Next i) - v (q1Prev i)) := by
  have hn (j : Fin N) : j.val = (i.val + 1) % N ↔ j = q1Next i := by
    change j.val = (q1Next i).val ↔ j = q1Next i
    exact Fin.val_eq_val _ _
  have hp (j : Fin N) : j.val = (i.val + N - 1) % N ↔ j = q1Prev i := by
    change j.val = (q1Prev i).val ↔ j = q1Prev i
    exact Fin.val_eq_val _ _
  simp [q1GridStiffness, Matrix.mulVec, dotProduct, hn, hp, Fin.val_eq_val,
    mul_assoc, sub_mul, Finset.sum_sub_distrib, ite_mul, ← Finset.mul_sum]

/-- The actual interpolator copies even nodes and averages adjacent coarse nodes
at odd fine-grid nodes, including the periodic boundary. -/
theorem q1_grid_interpolation_apply {N : ℕ} [NeZero N]
    (v : Fin N → ℂ) (i : Fin (2 * N)) :
    (q1GridInterpolation N *ᵥ v) i =
      if i.val % 2 = 0 then v (q1CoarseFloor i)
      else (v (q1CoarseFloor i) + v (q1Next (q1CoarseFloor i))) / 2 := by
  have hf (j : Fin N) : j.val = i.val / 2 ↔ j = q1CoarseFloor i := by
    change j.val = (q1CoarseFloor i).val ↔ j = q1CoarseFloor i
    exact Fin.val_eq_val _ _
  have hn (j : Fin N) : j.val = (i.val / 2 + 1) % N ↔ j = q1Next (q1CoarseFloor i) := by
    change j.val = (q1Next (q1CoarseFloor i)).val ↔ j = q1Next (q1CoarseFloor i)
    exact Fin.val_eq_val _ _
  by_cases h : i.val % 2 = 0
  · simp [q1GridInterpolation, Matrix.mulVec, dotProduct, h, hf, ite_mul]
  · simp [q1GridInterpolation, Matrix.mulVec, dotProduct, h, hf, hn,
      div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib, ite_mul]

end QuantumAlgorithmResearch.RitzQuantumAccess

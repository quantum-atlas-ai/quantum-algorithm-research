module

public import QuantumAlgorithmResearch.NsdeWiener.SparseOracleBridge

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

/-!
# Strict consumers for sparse slots and initial-state orientation
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSparseOracleBridgeRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Two equal linear diagonal contributions from a second-degree word
survive the four-slot padding and add in the selected matrix entry. -/
theorem repeated_diagonal_slots_add :
    (∑ tag : Fin 4, ∑ row : Fin 2, ∑ col : Fin 2,
      (if row = 0 then (1 / 2 : ℝ) else 0) *
        (if col = 0 then (1 / 2 : ℝ) * (if tag.val < 2 then (-1 : ℝ) else 0) else 0)) =
      -(1 / 2 : ℝ) := by
  rw [tagged_sparse_slot_overlap (1 / 2)
    (fun (tag : Fin 4) (_ _ : Fin 2) => if tag.val < 2 then (-1 : ℝ) else 0)
    (0 : Fin 2) (0 : Fin 2)]
  norm_num [Fin.sum_univ_succ]

/-- At every positive time the triangular flow separates opposite input
signs in the normalized density, for every common noisy third coordinate. -/
theorem triangular_output_distinguishes_input_sign
    (t z : ℝ) (ht : 0 < t) :
    normalizedRealCross (-Real.exp (-t)) (Real.exp (-t) * (1 - Real.exp (-t))) z <
      normalizedRealCross (Real.exp (-t)) (Real.exp (-t) * (1 - Real.exp (-t))) z := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  exact normalized_real_cross_opposite_first z (Real.exp_pos _)
    (mul_pos (Real.exp_pos _) (sub_pos.mpr he))

end QuantumAlgorithmResearchTests.NsdeWienerSparseOracleBridgeRegression

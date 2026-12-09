module

import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.FixedWeightEdges
import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.QLSAdversary
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open ExplicitQLS

/-- In a four-coordinate slice, the query at a new coordinate leaves two upper edges. -/
example : (upperMask ({0} : Finset (Fin 4)) 2 1).card = 2 := by
  calc
    _ = Nat.choose (Fintype.card (Fin 4) - ({0} : Finset (Fin 4)).card - 1) (2 - 1) :=
      upper_mask_degree _ _ _ (by decide) (by decide)
    _ = 2 := by decide

/-- For the same weights, a degree charge implies a bound on the row count. -/
example (rows queries : ℕ) (h : rows * 3 ≤ 128 * queries) :
    rows * 3 ≤ 64 * queries * 2 := by
  apply fixed_weight_budget rows 3 2 queries (by decide) (by decide)
  change rows * 3 ≤ 64 * queries * 2
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- The triangular action applied to the constructed solution recovers the bottom input. -/
example (E : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) :
    triangularAction (1 / 2) E (triangularSolution (1 / 2) E b) = (fun _ => 0, b) :=
  triangular_solution _ (by norm_num) E b

/-- An initial progress of eight with unit mask can only fall past the cutoff
within a budget satisfying the corresponding finite query charge. -/
example (W : ℕ → ℝ) (Q : ℕ) (hinit : W 0 = 8)
    (hstep : ∀ t < Q, W t ≤ W (t + 1) + 2)
    (hfinal : W Q ≤ 31 / 32 * W 0) : 8 ≤ 64 * (Q : ℝ) := by
  have h := query_charge W Q 1 (by simpa using hstep) hfinal
  simpa [hinit] using h

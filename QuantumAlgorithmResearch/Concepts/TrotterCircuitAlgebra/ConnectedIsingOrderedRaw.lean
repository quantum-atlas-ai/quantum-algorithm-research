module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.OrderedCommutatorAlpha

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang
/-! The actual ordered composition budget is bounded by all raw tuples.
There is deliberately no division by p!: different permutations can have
different nested commutator norms. The source's inverse factorials are
retained until the explicit nonnegative domination step below. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Domination after any outer linear action, needed to preserve nesting. -/
theorem orderedAdBudget_le_raw_map (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ)
    (L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ) :
    pfOrderedAdBudget xs B p L ≤
      ∑ idx : Fin p → Fin xs.length,
        ‖L (pfNestedCommList (B :: pfChosenList xs idx))‖ := by
  induction xs generalizing p L with
  | nil =>
    cases p with
    | zero => simp [pfOrderedAdBudget, pfCompositions,
        pfOrderedCompositionWord, pfChosenList, pfNestedCommList]
    | succ p =>
      have hempty : pfCompositions 0 (p+1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have h := (pfCompositions_mem q).mp hq
        simp at h
      simp [pfOrderedAdBudget, hempty]
  | cons X xs ih =>
    rw [pfOrderedAdBudget_cons]
    calc
      _ ≤ ∑ j : Fin (p+1),
          ∑ v : Fin (p-j.val) → Fin xs.length,
            ‖L (pfAdPower X (pfNestedCommList (B :: pfChosenList xs v)) j.val)‖ := by
        apply Finset.sum_le_sum
        intro j _
        have hf : (j.val.factorial : ℝ)⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos j.val))
        have hn := pfOrderedAdBudget_nonneg xs B (p-j.val)
          (L.comp (pfAdPowerLinear X j.val))
        exact (mul_le_of_le_one_left hn hf).trans (ih _ _)
      _ ≤ _ := pf_inner_block_sum_le_map X B xs p L

/-- Identity-action specialization: no ordering or permutation hypothesis. -/
theorem orderedAdBudget_le_raw (xs : List (Matrix I I ℂ))
    (B : Matrix I I ℂ) (p : ℕ) :
    pfOrderedAdBudget xs B p LinearMap.id ≤ pfCommAlphaInner xs B p :=
  orderedAdBudget_le_raw_map xs B p LinearMap.id

#print axioms orderedAdBudget_le_raw_map
#print axioms orderedAdBudget_le_raw
end TrotterConnectedIsingResearch

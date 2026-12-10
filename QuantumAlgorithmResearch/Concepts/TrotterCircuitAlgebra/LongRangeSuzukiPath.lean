module

public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Exact signed recursion coefficients indexed by the original five-way
path. The head is the outermost (highest-order) recursion branch. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace TrotterLongRangeResearch


def suzukiBranchCoefficient (j : ℕ) (b : Fin 5) : ℝ :=
  if b = 2 then 1-4*recursiveSuzukiScale j else recursiveSuzukiScale j

def truePathCoefficient : List (Fin 5) → ℝ
  | [] => 1
  | b :: rest => suzukiBranchCoefficient rest.length b*truePathCoefficient rest

theorem suzukiBranchCoefficient_abs_le_one (j : ℕ) (b : Fin 5) :
    |suzukiBranchCoefficient j b| ≤ 1 := by
  obtain ⟨hl,hu⟩ := recursiveSuzukiScale_bounds j
  unfold suzukiBranchCoefficient
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem truePathCoefficient_abs_le_one (path : List (Fin 5)) :
    |truePathCoefficient path| ≤ 1 := by
  induction path with
  | nil => norm_num [truePathCoefficient]
  | cons b rest ih =>
    rw [truePathCoefficient,abs_mul]
    exact (mul_le_mul (suzukiBranchCoefficient_abs_le_one _ _) ih (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul 1)

#print axioms suzukiBranchCoefficient
#print axioms truePathCoefficient
#print axioms suzukiBranchCoefficient_abs_le_one
#print axioms truePathCoefficient_abs_le_one
end TrotterLongRangeResearch

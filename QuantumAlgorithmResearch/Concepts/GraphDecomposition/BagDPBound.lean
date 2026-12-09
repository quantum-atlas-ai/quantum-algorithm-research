import Mathlib.Tactic

/-!
# Abstract bag-DP transition cost (Round 61)

A nice tree decomposition node has one of the forms
`leaf`, `introduce`, `forget`, or `join`, and carries a bag size.  The
single-step cost is `2 ^ bagSize`; if every bag has size at most `w+1`, then
each step costs at most `2 ^ (w+1)` and the whole tree costs at most
`nodeCount * 2 ^ (w+1)`.

This file formalises the abstract cost accounting only.  It does not
formalise the table semantics or the amplitude identity (those are the
paper proofs P1/P3 and remain outside Lean).
-/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace CircuitSimulationCostFrontier

/-- Abstract nice-tree node.  Every constructor stores the size of its bag. -/
inductive NiceNode where
  | leaf (bagSize : Nat)
  | introduce (bagSize : Nat) (child : NiceNode)
  | forget (bagSize : Nat) (child : NiceNode)
  | join (bagSize : Nat) (left right : NiceNode)

/-- Every bag in the tree has size at most `w+1`. -/
def BagBound (w : Nat) : NiceNode → Prop
  | .leaf s => s ≤ w + 1
  | .introduce s c => s ≤ w + 1 ∧ BagBound w c
  | .forget s c => s ≤ w + 1 ∧ BagBound w c
  | .join s l r => s ≤ w + 1 ∧ BagBound w l ∧ BagBound w r

/-- Number of nodes (all node kinds). -/
def nodeCount : NiceNode → Nat
  | .leaf _ => 1
  | .introduce _ c => 1 + nodeCount c
  | .forget _ c => 1 + nodeCount c
  | .join _ l r => 1 + nodeCount l + nodeCount r

/-- Cost of one transition: `2 ^ bagSize`. -/
def stepCost : NiceNode → Nat
  | .leaf s => 2 ^ s
  | .introduce s _ => 2 ^ s
  | .forget s _ => 2 ^ s
  | .join s _ _ => 2 ^ s

/-- Total transition cost over all nodes. -/
def totalCost : NiceNode → Nat
  | .leaf s => 2 ^ s
  | .introduce s c => 2 ^ s + totalCost c
  | .forget s c => 2 ^ s + totalCost c
  | .join s l r => 2 ^ s + totalCost l + totalCost r

/-- A single node with a bounded bag costs at most `2 ^ (w+1)`. -/
theorem stepCost_le {w : Nat} {t : NiceNode} (h : BagBound w t) :
    stepCost t ≤ 2 ^ (w + 1) := by
  cases t with
  | leaf s => exact Nat.pow_le_pow_right (by norm_num) h
  | introduce s c => exact Nat.pow_le_pow_right (by norm_num) h.1
  | forget s c => exact Nat.pow_le_pow_right (by norm_num) h.1
  | join s l r => exact Nat.pow_le_pow_right (by norm_num) h.1

/-- **Total bag-DP transition cost.** -/
theorem totalCost_le {w : Nat} {t : NiceNode} (h : BagBound w t) :
    totalCost t ≤ nodeCount t * 2 ^ (w + 1) := by
  induction t with
  | leaf s =>
      simp only [totalCost, nodeCount]
      simpa [stepCost] using stepCost_le h
  | introduce s c ih =>
      rcases h with ⟨hs, hc⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hchild := ih hc
      simp only [totalCost, nodeCount]
      nlinarith
  | forget s c ih =>
      rcases h with ⟨hs, hc⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hchild := ih hc
      simp only [totalCost, nodeCount]
      nlinarith
  | join s l r ihL ihR =>
      rcases h with ⟨hs, hL, hR⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hleft := ihL hL
      have hright := ihR hR
      simp only [totalCost, nodeCount]
      nlinarith

/-! ## Concrete small checks -/

/-- Two-node introduce chain, bag size 3. -/
def demoIntroduce : NiceNode :=
  .introduce 3 (.leaf 3)

theorem demoIntroduce_bound : BagBound 3 demoIntroduce := by
  norm_num [demoIntroduce, BagBound]

theorem demoIntroduce_cost : totalCost demoIntroduce = 16 := by
  norm_num [demoIntroduce, totalCost]

example : totalCost demoIntroduce ≤ 2 * 2 ^ (3 + 1) := by
  have h := totalCost_le (w := 3) demoIntroduce_bound
  norm_num [demoIntroduce, nodeCount] at h ⊢
  exact h

/-- Join node with two leaves, bag size 4. -/
def demoJoin : NiceNode :=
  .join 4 (.leaf 4) (.leaf 4)

theorem demoJoin_bound : BagBound 3 demoJoin := by
  norm_num [demoJoin, BagBound]

theorem demoJoin_cost : totalCost demoJoin = 48 := by
  norm_num [demoJoin, totalCost]

example : totalCost demoJoin ≤ 3 * 2 ^ (3 + 1) := by
  have h := totalCost_le (w := 3) demoJoin_bound
  norm_num [demoJoin, nodeCount] at h ⊢
  exact h

end CircuitSimulationCostFrontier

module

public import QuantumAlgorithmResearch.SinglePairResistance.GroundedPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The uniform layer flow on a complete binary heap tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- The reciprocal of the size of the heap layer containing a node. -/
def layerMass {m : ℕ} (v : Node m) : ℝ :=
  1 / (2 : ℝ) ^ (heap v + 1).log2

/-- The root is the only vertex on its layer. -/
theorem layerMass_root (m : ℕ) : layerMass (root m) = 1 := by
  norm_num [layerMass, heap_root]

/-- Each child carries half its parent's uniform flow. -/
theorem layerMass_child {m : ℕ} (e : TreeEdge m) :
    layerMass (child e) = layerMass (Sum.inl e.1) / 2 := by
  let n := heap (Sum.inl e.1 : Node m) + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have he : heap (child e) + 1 = 2 * n + e.2.val := by
    rw [heap_child]
    change 2 * e.1.val + e.2.val + 1 + 1 = 2 * (e.1.val + 1) + e.2.val
    omega
  have hlog : (2 * n + e.2.val).log2 = n.log2 + 1 := by
    apply (Nat.log2_eq_iff (by omega)).2
    have l := Nat.log2_self_le hn
    have h := Nat.lt_log2_self (n := n)
    have ej := e.2.isLt
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    omega
  simp only [layerMass, he, hlog, pow_succ]
  rw [div_mul_eq_div_div]

/-- All leaves of a complete tree lie on a single layer of size q. -/
theorem layerMass_leaf {m d : ℕ} (hq : m+1 = 2 ^ d) (i : Fin (m+1)) :
    layerMass (Sum.inr i : Node m) = 1 / ((m+1 : ℕ) : ℝ) := by
  have hi := i.isLt
  have hd : (heap (Sum.inr i : Node m) + 1).log2 = d := by
    apply (Nat.log2_eq_iff (by omega)).2
    change 2 ^ d ≤ m + i.val + 1 ∧ m + i.val + 1 < 2 ^ (d+1)
    rw [pow_succ, ← hq]
    omega
  rw [layerMass, hd, hq]
  norm_num

/-- Every nonroot vertex occurs exactly once as a child. -/
private theorem child_image {m : ℕ} :
    (Finset.univ.image (@child m)) = Finset.univ.erase (root m) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨e, rfl⟩ h
    have h₀ := congrArg heap h
    rw [heap_child, heap_root] at h₀
    omega
  · intro h
    have hv : 0 < heap v := Nat.pos_of_ne_zero fun z => h (heap_injective m (z.trans (heap_root m).symm))
    have ht := (finSumFinEquiv v).isLt
    change heap v < m + (m+1) at ht
    let i : Fin m := ⟨(heap v - 1) / 2, by omega⟩
    let j : Fin 2 := ⟨(heap v - 1) % 2, by omega⟩
    refine ⟨(i,j), heap_injective m ?_⟩
    rw [heap_child]
    dsimp [i,j]
    omega

/-- Discrete integration by parts for the uniform layer flow. Its divergence is one at the
root and minus the uniform measure at the leaves. -/
theorem uniform_tree_pair {m d : ℕ} (hq : m+1 = 2 ^ d) (f : Node m → ℝ) :
    (∑ e : TreeEdge m, layerMass (child e) * (f (Sum.inl e.1) - f (child e))) =
    f (root m) - (∑ i : Fin (m+1), f (Sum.inr i)) / ((m+1 : ℕ) : ℝ) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have up : (∑ e : TreeEdge m, layerMass (child e) * f (Sum.inl e.1)) =
      ∑ i : Fin m, layerMass (Sum.inl i) * f (Sum.inl i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [layerMass_child, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have dn : (∑ e : TreeEdge m, layerMass (child e) * f (child e)) + f (root m) =
      ∑ v : Node m, layerMass v * f v := by
    have hc : (∑ e : TreeEdge m, layerMass (child e) * f (child e)) =
        ∑ v ∈ Finset.univ.image (@child m), layerMass v * f v := by
      rw [Finset.sum_image (child_injective m).injOn]
    rw [hc, child_image]
    simpa only [layerMass_root, one_mul] using
      Finset.sum_erase_add Finset.univ (fun v => layerMass v * f v) (Finset.mem_univ (root m))
  rw [Fintype.sum_sum_type] at dn
  simp only [layerMass_leaf hq] at dn
  rw [up]
  have h : (∑ i : Fin (m+1), 1 / ((m+1 : ℕ) : ℝ) * f (Sum.inr i)) =
      (∑ i : Fin (m+1), f (Sum.inr i)) / ((m+1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  linarith

/-- The gradient of reciprocal layer size is the uniform current along each tree edge. -/
theorem layerMass_diff {m : ℕ} (e : TreeEdge m) :
    layerMass (Sum.inl e.1) - layerMass (child e) = layerMass (child e) := by
  rw [layerMass_child]
  ring

/-- The exact unit-flow energy of a complete binary tree. -/
theorem layerMass_energy {m d : ℕ} (hq : m+1 = 2 ^ d) :
    (∑ e : TreeEdge m, layerMass (child e) ^ 2) = 1 - 1 / ((m+1 : ℕ) : ℝ) := by
  have h := uniform_tree_pair hq (@layerMass m)
  simp only [layerMass_diff, ← pow_two, layerMass_root, layerMass_leaf hq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hq₀ : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  simp only [mul_div_cancel₀ _ hq₀] at h
  exact h

end QuantumAlgorithmResearch.SinglePairResistance.Direct

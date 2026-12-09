module

public import QuantumAlgorithmResearch.SinglePairResistance.MatchedGraphProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

The tree, leaf and matching sums compute the quadratic form of the actual graph Laplacian.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- Heap children are exactly the two vertices picked by the parent predicate. -/
private theorem parent_iff_child {m : ℕ} (i : Fin m) (v : Node m) :
    parentOf (Sum.inl i) v ↔ ∃ j : Fin 2, child (i, j) = v := by
  change (i.val < m ∧ (heap v = 2 * i.val + 1 ∨ heap v = 2 * i.val + 2)) ↔ _
  simp only [i.isLt, true_and]
  constructor
  · rintro (h | h)
    · refine ⟨0, heap_injective m ?_⟩
      rw [heap_child, h]
      rfl
    · refine ⟨1, heap_injective m ?_⟩
      rw [heap_child, h]
      have h₁ : ((1 : Fin 2) : ℕ) = 1 := rfl
      change 2 * i.val + (1 : Fin 2).val + 1 = _
      omega
  · rintro ⟨j, rfl⟩
    rw [heap_child]
    change 2 * i.val + j.val + 1 = 2 * i.val + 1 ∨
      2 * i.val + j.val + 1 = 2 * i.val + 2
    have jlt := j.isLt
    omega

/-- The parent-oriented adjacency energy counts the same tree terms once. -/
private theorem treeEnergy_as_pairs {m : ℕ} (g : Node m → ℝ) :
    (∑ u, ∑ v, if parentOf u v then (g u - g v) ^ 2 else 0) = treeEnergy g := by
  rw [Fintype.sum_sum_type]
  have noLeaf (i : Fin (m+1)) (v : Node m) : ¬ parentOf (Sum.inr i) v := by
    intro hp
    have h := hp.1
    change m + i.val < m at h
    omega
  simp only [noLeaf, ite_false, Finset.sum_const_zero, add_zero]
  unfold treeEnergy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have rows : (Finset.univ.filter (parentOf (Sum.inl i))) =
      Finset.univ.image (fun j : Fin 2 => child (i, j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact parent_iff_child i v
  rw [rows, Finset.sum_image]
  intro a _ b _ h
  exact (Prod.mk.inj (child_injective m h)).2

/-- The leaf-only directed predicate in one tree. -/
private def lateral {m : ℕ} (G : LeafGraph (m+1)) (u v : Node m) : Prop :=
  match u, v with
  | .inr i, .inr j => G.adjacent i j = true
  | _, _ => False

/-- A parent edge cannot also be a leaf-layer edge. -/
private theorem parent_not_lateral {m : ℕ} (G : LeafGraph (m+1)) (u v : Node m)
    (h : lateral G u v) : ¬ parentOf u v := by
  cases u with
  | inl i => exact False.elim h
  | inr i =>
    intro p
    have hp := p.1
    change m + i.val < m at hp
    omega

/-- In one tree, the weighted directed pairs split into both tree orientations and leaf edges. -/
private theorem side_pair {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) (s : Bool) (u v : Node m) :
    weight G x (s, u) (s, v) * (f (s, u) - f (s, v)) ^ 2 =
      (if parentOf u v then (f (s, u) - f (s, v)) ^ 2 else 0) +
      (if parentOf v u then (f (s, u) - f (s, v)) ^ 2 else 0) +
      (if lateral G u v then (f (s, u) - f (s, v)) ^ 2 else 0) := by
  have hmatch : matchingBit (s, u) (s, v) = none := by
    cases u <;> cases v <;> simp [matchingBit]
  have hfixed : fixedEdge G (s, u) (s, v) ↔ parentOf u v ∨ parentOf v u ∨ lateral G u v := by
    unfold fixedEdge
    change (s = s ∧ (parentOf u v ∨ parentOf v u ∨ lateral G u v)) ↔ _
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
  have apart : parentOf u v → ¬ parentOf v u := by
    intro p q
    rcases p.2 with hp | hp <;> rcases q.2 with hq | hq <;> omega
  have latSym : lateral G u v → lateral G v u := by
    cases u <;> cases v <;> simp only [lateral, imp_self, G.symmetric]
  rw [weight, hmatch]
  simp only [hfixed]
  by_cases p : parentOf u v
  · have nc := apart p
    have nl : ¬ lateral G u v := fun h => parent_not_lateral G u v h p
    simp [p, nc, nl]
  · by_cases q : parentOf v u
    · have nl : ¬ lateral G u v := fun h => parent_not_lateral G v u (latSym h) q
      simp [p, q, nl]
    · by_cases h : lateral G u v <;> simp [p, q, h]

/-- Same-side directed matrix terms count the undirected tree and leaf energies twice. -/
private theorem side_pair_sum {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) (s : Bool) :
    (∑ u : Node m, ∑ v : Node m, weight G x (s, u) (s, v) *
      (f (s, u) - f (s, v)) ^ 2) =
      2 * (treeEnergy (fun u => f (s, u)) + G.energy (fun i => f (s, Sum.inr i))) := by
  simp only [side_pair, Finset.sum_add_distrib]
  have rev : (∑ u : Node m, ∑ v : Node m,
      if parentOf v u then (f (s, u) - f (s, v)) ^ 2 else 0) =
        treeEnergy (fun u => f (s, u)) := by
    rw [← treeEnergy_as_pairs]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split <;> ring
  have across : (∑ u : Node m, ∑ v : Node m,
      if lateral G u v then (f (s, u) - f (s, v)) ^ 2 else 0) =
      2 * G.energy (fun i => f (s, Sum.inr i)) := by
    unfold LeafGraph.energy
    rw [Fintype.sum_sum_type]
    simp [Fintype.sum_sum_type, lateral]
    ring
  rw [rev, across]
  have forward := treeEnergy_as_pairs (fun u : Node m => f (s, u))
  rw [forward]
  ring

/-- The false-to-true directed matrix terms count each matching edge once. -/
private theorem crossing_pair_sum {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) :
    (∑ u : Node m, ∑ v : Node m, weight G x (false, u) (true, v) *
      (f (false, u) - f (true, v)) ^ 2) =
      ∑ i : Fin (m+1), conductance (x i) * (f (false, Sum.inr i) - f (true, Sum.inr i)) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, cross_weight, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The energy used in the tree comparison is exactly the quadratic form of the explicit graph. -/
theorem direct_energy_eq {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) : energy G x f = ∑ u, f u * laplacian G x f u := by
  rw [laplacian_energy]
  have swapCross : (∑ u : Node m, ∑ v : Node m, weight G x (true, u) (false, v) *
      (f (true, u) - f (false, v)) ^ 2) =
      ∑ u : Node m, ∑ v : Node m, weight G x (false, u) (true, v) *
      (f (false, u) - f (true, v)) ^ 2 := by
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [weight_symm G x (true, v) (false, u)]
      ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rw [swapCross, side_pair_sum, side_pair_sum, crossing_pair_sum]
  unfold energy
  ring

/-- The actual weighted graph Laplacian satisfies the normalized gap in weighted mean-zero
potential coordinates, given the Poincaré inequality of its simple leaf graph. -/
theorem direct_laplacian_gap {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ)
    (leafCap : ∀ i, (Finset.univ.filter fun j => G.adjacent i j = true).card ≤ 8)
    (leafGap : ∀ g : Fin (m+1) → ℝ,
      (∑ i, (g i - (∑ j, g j) / ((m+1 : ℕ) : ℝ)) ^ 2) ≤ 10 * G.energy g)
    (orth : ∑ v, weightedDegree G x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree G x v * f v ^ 2) ≤ ∑ v, f v * laplacian G x f v := by
  rw [← direct_energy_eq]
  exact normalized_gap_of_leaf_gap G x f leafCap leafGap orth

end QuantumAlgorithmResearch.SinglePairResistance.Direct

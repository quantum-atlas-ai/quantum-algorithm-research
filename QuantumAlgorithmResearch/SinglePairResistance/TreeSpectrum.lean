module

public import QuantumAlgorithmResearch.SinglePairResistance.ResistanceWitness
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Heap-labelled trees and the Rayleigh-quotient comparison for the matched tree construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- A heap-labelled binary tree has m internal vertices and m+1 leaves. -/
abbrev Node (m : ℕ) := Fin m ⊕ Fin (m + 1)

/-- An edge from an internal vertex to one of its two children. -/
abbrev TreeEdge (m : ℕ) := Fin m × Fin 2

/-- The child with heap index 2*parent + childNumber + 1, in zero-based indexing. -/
def child {m : ℕ} (e : TreeEdge m) : Node m :=
  finSumFinEquiv.symm (Fin.cast (by omega) (finProdFinEquiv e).succ)

/-- Every nonroot vertex is a child at most once. -/
theorem child_injective (m : ℕ) : Function.Injective (@child m) := by
  intro e f h
  have hh := finSumFinEquiv.symm.injective h
  have hv := congrArg Fin.val hh
  change (finProdFinEquiv e).val + 1 = (finProdFinEquiv f).val + 1 at hv
  exact finProdFinEquiv.injective (Fin.ext (by omega))

/-- Heap indices strictly increase from parent to child, ruling out tree loops. -/
theorem parent_lt_child {m : ℕ} (e : TreeEdge m) :
    (finSumFinEquiv (Sum.inl e.1 : Node m)).val < (finSumFinEquiv (child e)).val := by
  simp only [child, Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.val_cast,
    Fin.val_castAdd, Fin.val_succ]
  change e.1.val < e.2.val + 2 * e.1.val + 1
  omega

/-- The energy of the unit tree edges, each counted once. -/
def treeEnergy {m : ℕ} (g : Node m → ℝ) : ℝ :=
  ∑ e : TreeEdge m, (g (Sum.inl e.1) - g (child e)) ^ 2

/-- Squared values above the leaves are controlled by tree energy and leaf boundary values. -/
theorem tree_mass_le {m : ℕ} (g : Node m → ℝ) :
    ∑ v, g v ^ 2 ≤ 6 * treeEnergy g + 12 * ∑ i : Fin (m + 1), g (Sum.inr i) ^ 2 := by
  have childMass : (∑ e : TreeEdge m, g (child e) ^ 2) ≤ ∑ v : Node m, g v ^ 2 := by
    calc
      _ = ∑ v ∈ Finset.univ.image (@child m), g v ^ 2 := by
        rw [Finset.sum_image (child_injective m).injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have parentMass : (∑ e : TreeEdge m, g (Sum.inl e.1) ^ 2) =
      2 * ∑ i : Fin m, g (Sum.inl i) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [two_mul]
  have perEdge (e : TreeEdge m) : g (Sum.inl e.1) ^ 2 ≤
      3 * (g (Sum.inl e.1) - g (child e)) ^ 2 + (3 / 2 : ℝ) * g (child e) ^ 2 := by
    nlinarith [sq_nonneg (2 * g (Sum.inl e.1) - 3 * g (child e))]
  have balance := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (TreeEdge m))) => perEdge e
  rw [parentMass, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at balance
  change _ ≤ 3 * treeEnergy g + _ at balance
  rw [Fintype.sum_sum_type] at childMass ⊢
  have leaves : 0 ≤ ∑ i : Fin (m + 1), g (Sum.inr i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Vertex type of the two trees. -/
abbrev Vertex (m : ℕ) := Bool × Node m

/-- The two trees have exactly four times the number of leaves of one tree, minus two, vertices. -/
theorem card_vertex (m : ℕ) : Fintype.card (Vertex m) = 4 * (m + 1) - 2 := by
  simp
  omega

/-- A fixed simple undirected leaf topology on one side. -/
structure LeafGraph (q : ℕ) where
  adjacent : Fin q → Fin q → Bool
  symmetric : ∀ i j, adjacent i j = adjacent j i
  loopless : ∀ i, adjacent i i = false

/-- One of the four forward Margulis–Gabber–Galil shears on the modular grid. -/
def mggForward {k : ℕ} (g : Fin 4) (u : Fin k × Fin k) : Fin k × Fin k :=
  if g.val < 2 then
    (⟨(u.1.val + 2 * u.2.val + g.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt u.1.isLt)⟩, u.2)
  else
    (u.1, ⟨(u.2.val + 2 * u.1.val + (g.val - 2)) % k, Nat.mod_lt _
      (Nat.zero_lt_of_lt u.2.isLt)⟩)

/-- The simple MGG graph: traverse any forward shear in either direction and discard loops. -/
def mgg (k : ℕ) : LeafGraph (k * k) where
  adjacent u v := decide (u ≠ v ∧
    ((∃ g : Fin 4, mggForward g (finProdFinEquiv.symm u) = finProdFinEquiv.symm v) ∨
     (∃ g : Fin 4, mggForward g (finProdFinEquiv.symm v) = finProdFinEquiv.symm u)))
  symmetric u v := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact and_congr ne_comm or_comm
  loopless u := by simp

/-- Each modular shear fixes one coordinate and translates the other, hence is injective. -/
theorem mggForward_injective {k : ℕ} (g : Fin 4) : Function.Injective (@mggForward k g) := by
  intro u v huv
  unfold mggForward at huv
  split at huv
  · have h₂ := congrArg (fun p : Fin k × Fin k => p.2) huv
    change u.2 = v.2 at h₂
    have hmod : Nat.ModEq k (u.1.val + (2 * u.2.val + g.val))
        (v.1.val + (2 * u.2.val + g.val)) := by
      change (u.1.val + (2 * u.2.val + g.val)) % k =
        (v.1.val + (2 * u.2.val + g.val)) % k
      have h₁ := congrArg (fun p : Fin k × Fin k => p.1.val) huv
      simpa [← h₂, Nat.add_assoc] using h₁
    have h₁ := (Nat.ModEq.add_right_cancel' (2 * u.2.val + g.val) hmod)
    rw [Nat.ModEq, Nat.mod_eq_of_lt u.1.isLt, Nat.mod_eq_of_lt v.1.isLt] at h₁
    exact Prod.ext (Fin.ext h₁) h₂
  · have h₁ := congrArg (fun p : Fin k × Fin k => p.1) huv
    change u.1 = v.1 at h₁
    have hmod : Nat.ModEq k (u.2.val + (2 * u.1.val + (g.val - 2)))
        (v.2.val + (2 * u.1.val + (g.val - 2))) := by
      change (u.2.val + (2 * u.1.val + (g.val - 2))) % k =
        (v.2.val + (2 * u.1.val + (g.val - 2))) % k
      have h₂ := congrArg (fun p : Fin k × Fin k => p.2.val) huv
      simpa [← h₁, Nat.add_assoc] using h₂
    have h₂ := (Nat.ModEq.add_right_cancel' (2 * u.1.val + (g.val - 2)) hmod)
    rw [Nat.ModEq, Nat.mod_eq_of_lt u.2.isLt, Nat.mod_eq_of_lt v.2.isLt] at h₂
    exact Prod.ext h₁ (Fin.ext h₂)

/-- A simple MGG row has at most eight neighbors, one for each shear direction. -/
theorem mgg_degree (k : ℕ) (u : Fin (k*k)) :
    (Finset.univ.filter fun v => (mgg k).adjacent u v = true).card ≤ 8 := by
  let perm (g : Fin 4) : Equiv.Perm (Fin k × Fin k) := Equiv.ofBijective (mggForward g)
    ⟨mggForward_injective g, Finite.surjective_of_injective (mggForward_injective g)⟩
  let location := finProdFinEquiv.symm u
  let points := fun g : Fin 4 ⊕ Fin 4 => finProdFinEquiv
    (g.elim (fun i => perm i location) (fun i => (perm i).symm location))
  have included : (Finset.univ.filter fun v => (mgg k).adjacent u v = true) ⊆
      Finset.univ.image points := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    simp only [mgg, decide_eq_true_iff] at h
    rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, by
        change finProdFinEquiv (mggForward i location) = v
        rw [show mggForward i location = finProdFinEquiv.symm v from hi, Equiv.apply_symm_apply]⟩
    · have hi' : perm i (finProdFinEquiv.symm v) = location := hi
      exact Finset.mem_image.mpr ⟨.inr i, Finset.mem_univ _, by
        change finProdFinEquiv ((perm i).symm location) = v
        rw [← hi', Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩
  exact (Finset.card_le_card included).trans (Finset.card_image_le.trans (by simp))

/-- Energy on a simple leaf graph, dividing by two because directed pairs are summed. -/
def LeafGraph.energy {q : ℕ} (G : LeafGraph q) (f : Fin q → ℝ) : ℝ :=
  (∑ i, ∑ j, if G.adjacent i j then (f i - f j) ^ 2 else 0) / 2

/-- Leaf energies are nonnegative. -/
theorem LeafGraph.energy_nonneg {q : ℕ} (G : LeafGraph q) (f : Fin q → ℝ) : 0 ≤ G.energy f := by
  unfold LeafGraph.energy
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split <;> positivity) (by norm_num)

/-- A matching edge conductance encoded by one hidden bit. -/
def conductance (b : Bool) : ℝ := if b then 2 else 1

/-- Tree, leaf and matching energy of the same potential on the constructed network. -/
def energy {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool) (f : Vertex m → ℝ) : ℝ :=
  (treeEnergy (fun v => f (false, v)) + treeEnergy (fun v => f (true, v))) +
  (G.energy (fun i => f (false, Sum.inr i)) + G.energy (fun i => f (true, Sum.inr i))) +
  ∑ i : Fin (m+1), conductance (x i) * (f (false, Sum.inr i) - f (true, Sum.inr i)) ^ 2

/-- The mean of the leaves on a given side. -/
def leafMean {m : ℕ} (f : Vertex m → ℝ) (s : Bool) : ℝ :=
  (∑ i : Fin (m+1), f (s, Sum.inr i)) / (m + 1 : ℕ)

/-- Centering at the leaf mean gives zero total deviation. -/
theorem sum_sub_leafMean {m : ℕ} (f : Vertex m → ℝ) (s : Bool) :
    ∑ i : Fin (m+1), (f (s, Sum.inr i) - leafMean f s) = 0 := by
  have hp : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  simp only [leafMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hp.ne', sub_self]

/-- Moving the center away from the leaf mean costs exactly the squared center shift per leaf. -/
theorem leaf_mass_shift {m : ℕ} (f : Vertex m → ℝ) (s : Bool) (c : ℝ) :
    (∑ i : Fin (m+1), (f (s, Sum.inr i) - c) ^ 2) =
    (∑ i : Fin (m+1), (f (s, Sum.inr i) - leafMean f s) ^ 2) +
      ((m+1 : ℕ) : ℝ) * (leafMean f s - c) ^ 2 := by
  calc
    _ = ∑ i : Fin (m+1), ((f (s, Sum.inr i) - leafMean f s) ^ 2 +
        2 * (leafMean f s - c) * (f (s, Sum.inr i) - leafMean f s) +
        (leafMean f s - c) ^ 2) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_leafMean, mul_zero,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Matching unit weights already control the squared difference of the two leaf means. -/
theorem mean_difference_le {m : ℕ} (x : Fin (m+1) → Bool) (f : Vertex m → ℝ) :
    ((m+1 : ℕ) : ℝ) * (leafMean f false - leafMean f true) ^ 2 ≤
      ∑ i : Fin (m+1), conductance (x i) *
        (f (false, Sum.inr i) - f (true, Sum.inr i)) ^ 2 := by
  let q : ℝ := ((m+1 : ℕ) : ℝ)
  have hp : 0 < q := by dsimp [q]; positivity
  let diff := fun i : Fin (m+1) => f (false, Sum.inr i) - f (true, Sum.inr i)
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m+1)))) (f := diff)
  simp only [Finset.card_univ, Fintype.card_fin] at cs
  have hmean : leafMean f false - leafMean f true = (∑ i, diff i) / q := by
    rw [leafMean, leafMean, ← sub_div, Finset.sum_sub_distrib]
  rw [hmean]
  calc
    _ ≤ ∑ i, diff i ^ 2 := by
      change q * ((∑ i, diff i) / q) ^ 2 ≤ _
      rw [div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hp)).2
      calc
        _ ≤ q * (q * ∑ i, diff i ^ 2) := mul_le_mul_of_nonneg_left cs hp.le
        _ = _ := by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      apply le_mul_of_one_le_left (sq_nonneg _)
      cases x i <;> simp [conductance]

/-- The tree and matching lifts turn a leaf Poincaré bound into the global weighted
Rayleigh inequality. For actual weighted degrees this is the normalized Laplacian
gap bound in its variational form. -/
theorem weighted_rayleigh {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ) (degree : Vertex m → ℝ)
    (degreeCap : ∀ v, degree v ≤ 12)
    (leafGap : ∀ g : Fin (m+1) → ℝ,
      (∑ i, (g i - (∑ j, g j) / ((m+1 : ℕ) : ℝ)) ^ 2) ≤ 10 * G.energy g) :
    ∃ c : ℝ, (∑ v, degree v * (f v - c) ^ 2) ≤ 1440 * energy G x f := by
  let c := (leafMean f false + leafMean f true) / 2
  refine ⟨c, ?_⟩
  let g₀ := fun v : Node m => f (false, v) - c
  let g₁ := fun v : Node m => f (true, v) - c
  have weighted : (∑ v : Vertex m, degree v * (f v - c) ^ 2) ≤
      12 * ∑ v : Vertex m, (f v - c) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (degreeCap v) (sq_nonneg _)
  have allVertices : (∑ v : Vertex m, (f v - c) ^ 2) =
      (∑ v, g₀ v ^ 2) + ∑ v, g₁ v ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [g₀, g₁, add_comm]
  have shift (s : Bool) : treeEnergy (fun v => f (s, v) - c) = treeEnergy (fun v => f (s, v)) := by
    unfold treeEnergy
    exact Finset.sum_congr rfl fun _ _ => by ring
  have t₀ := tree_mass_le g₀
  have t₁ := tree_mass_le g₁
  change _ ≤ 6 * treeEnergy (fun v => f (false, v) - c) + _ at t₀
  change _ ≤ 6 * treeEnergy (fun v => f (true, v) - c) + _ at t₁
  rw [shift] at t₀ t₁
  have l₀ := leafGap (fun i => f (false, Sum.inr i))
  have l₁ := leafGap (fun i => f (true, Sum.inr i))
  have shift₀ := leaf_mass_shift f false c
  have shift₁ := leaf_mass_shift f true c
  have together :
      (∑ i : Fin (m+1), g₀ (Sum.inr i) ^ 2) + (∑ i : Fin (m+1), g₁ (Sum.inr i) ^ 2) ≤
        10 * (G.energy (fun i => f (false, Sum.inr i)) + G.energy (fun i => f (true, Sum.inr i))) +
        (∑ i : Fin (m+1), conductance (x i) *
          (f (false, Sum.inr i) - f (true, Sum.inr i)) ^ 2) / 2 := by
    change (∑ i : Fin (m+1), (f (false, Sum.inr i) - c) ^ 2) +
      (∑ i : Fin (m+1), (f (true, Sum.inr i) - c) ^ 2) ≤ _
    rw [shift₀, shift₁]
    have center : ((m+1 : ℕ) : ℝ) * (leafMean f false - c) ^ 2 +
        ((m+1 : ℕ) : ℝ) * (leafMean f true - c) ^ 2 =
        ((m+1 : ℕ) : ℝ) * (leafMean f false - leafMean f true) ^ 2 / 2 := by dsimp [c]; ring
    change (∑ i, (f (false, Sum.inr i) - leafMean f false) ^ 2) ≤ _ at l₀
    change (∑ i, (f (true, Sum.inr i) - leafMean f true) ^ 2) ≤ _ at l₁
    linarith [mean_difference_le x f]
  rw [allVertices] at weighted
  unfold energy
  have nonnegTree (s : Bool) : 0 ≤ treeEnergy (fun v => f (s, v)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nonnegMatch : 0 ≤ ∑ i : Fin (m+1), conductance (x i) *
      (f (false, Sum.inr i) - f (true, Sum.inr i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by cases x i <;> simp [conductance]) (sq_nonneg _)
  linarith [nonnegTree false, nonnegTree true]

end QuantumAlgorithmResearch.SinglePairResistance.Direct

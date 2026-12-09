module

public import QuantumAlgorithmResearch.SinglePairResistance.DirectGraph
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Graph legality and the weighted-degree cap for the explicit direct layout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- The inverse heap indexing is injective. -/
theorem heap_injective (m : ℕ) : Function.Injective (@heap m) :=
  fun _ _ h => finSumFinEquiv.injective (Fin.ext h)

/-- The heap root of either tree. -/
def root (m : ℕ) : Node m := finSumFinEquiv.symm ⟨0, by omega⟩

/-- The root has zero heap index. -/
theorem heap_root (m : ℕ) : heap (root m) = 0 := by simp [heap, root]

/-- The heap label of a concrete child edge target. -/
theorem heap_child {m : ℕ} (e : TreeEdge m) : heap (child e) = 2 * e.1.val + e.2.val + 1 := by
  simp only [heap, child, Equiv.apply_symm_apply, Fin.val_cast, Fin.val_succ]
  change e.2.val + 2 * e.1.val + 1 = _
  omega

/-- The root is an internal vertex as soon as the tree has children. -/
theorem root_internal {m : ℕ} (hm : 0 < m) : root m = Sum.inl ⟨0, hm⟩ := by
  apply heap_injective m
  rw [heap_root]
  rfl

/-- The named root has exactly the two heap children as neighbors. -/
theorem root_ports {m : ℕ} (G : LeafGraph (m+1)) (hm : 0 < m) (s : Bool) :
    (neighbors G (s, root m)).length = 2 := by
  let i : Fin m := ⟨0, hm⟩
  let left : Vertex m := (s, child (i, (0 : Fin 2)))
  let right : Vertex m := (s, child (i, (1 : Fin 2)))
  have hl : heap left.2 = 1 := heap_child (i, (0 : Fin 2))
  have hr : heap right.2 = 2 := heap_child (i, (1 : Fin 2))
  have hn : left ≠ right := fun h => by
    have he := congrArg (fun w : Vertex m => heap w.2) h
    change heap left.2 = heap right.2 at he
    omega
  have adjacent_iff (v : Vertex m) : adjacent G (s, root m) v ↔ v = left ∨ v = right := by
    have absent : matchingBit (s, root m) v = none := by
      rw [root_internal hm]
      cases v.2 <;> rfl
    have noParent : ¬ parentOf v.2 (root m) := by
      intro p
      have z := heap_root m
      rcases p.2 with h | h <;> omega
    have fixed : fixedEdge G (s, root m) v ↔ s = v.1 ∧ parentOf (root m) v.2 := by
      unfold fixedEdge
      rw [root_internal hm]
      have noParent' : ¬ parentOf v.2 (Sum.inl (⟨0, hm⟩ : Fin m)) := by
        simpa only [root_internal hm] using noParent
      cases hv : v.2 <;> rw [hv] at noParent' <;> simp [noParent']
    have forward : parentOf (root m) v.2 ↔ heap v.2 = 1 ∨ heap v.2 = 2 := by
      unfold parentOf
      simp [heap_root, hm]
    rw [adjacent, absent, fixed, forward]
    simp only [Option.isSome_none, Bool.false_eq_true, or_false]
    constructor
    · rintro ⟨hs, h | h⟩
      · left
        exact Prod.ext hs.symm (heap_injective _ (h.trans hl.symm))
      · right
        exact Prod.ext hs.symm (heap_injective _ (h.trans hr.symm))
    · rintro (rfl | rfl)
      · exact ⟨rfl, Or.inl hl⟩
      · exact ⟨rfl, Or.inr hr⟩
  have row : Finset.univ.filter (adjacent G (s, root m)) = {left, right} := by
    ext v
    simp [adjacent_iff]
  simp [neighbors, row, hn]

/-- A nonroot node has a parent with strictly smaller heap index. -/
theorem exists_parent {m : ℕ} (v : Node m) (h : heap v ≠ 0) :
    ∃ u : Node m, parentOf u v ∧ heap u < heap v := by
  have bound := (finSumFinEquiv v).isLt
  change heap v < m + (m+1) at bound
  let u := finSumFinEquiv.symm (⟨(heap v - 1) / 2, by omega⟩ : Fin (m + (m+1)))
  have hu : heap u = (heap v - 1) / 2 := by simp [heap, u]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩ <;> rw [hu] <;> omega

/-- Every node on a side can be reached from its root along tree edges. -/
theorem reachable_from_root {m : ℕ} (G : LeafGraph (m+1)) (side : Bool) (v : Node m) :
    Relation.ReflTransGen (adjacent G) (side, root m) (side, v) := by
  suffices ∀ n : ℕ, ∀ w : Node m, heap w = n →
      Relation.ReflTransGen (adjacent G) (side, root m) (side, w) from this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    by_cases h : heap w = 0
    · have hw' := heap_injective m (h.trans (heap_root m).symm)
      rw [hw']
    · obtain ⟨u, pe, smaller⟩ := exists_parent w h
      exact (ih _ (smaller.trans_eq hw) u rfl).tail (Or.inl ⟨rfl, Or.inl pe⟩)

/-- All vertices of the direct matching construction are connected, even before using leaf edges. -/
theorem connected {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) :
    Relation.ReflTransGen (adjacent G) u v := by
  have reverse {a b : Vertex m} (h : Relation.ReflTransGen (adjacent G) a b) :
      Relation.ReflTransGen (adjacent G) b a := by
    induction h with
    | refl => exact .refl
    | tail _ edge ih => exact (Relation.ReflTransGen.single ((adjacent_symm G _ _).1 edge)).trans ih
  let i : Fin (m+1) := ⟨0, by omega⟩
  have viaLeaf (s : Bool) :
      Relation.ReflTransGen (adjacent G) (s, root m) (s, Sum.inr i) :=
    reachable_from_root G s (Sum.inr i)
  have across : Relation.ReflTransGen (adjacent G) (u.1, root m) (v.1, root m) := by
    by_cases h : u.1 = v.1
    · rw [h]
    · have step : adjacent G (u.1, Sum.inr i) (v.1, Sum.inr i) := by
        exact Or.inr (by simp [matchingBit, h])
      exact ((viaLeaf u.1).tail step).trans (reverse (viaLeaf v.1))
  exact (reverse (reachable_from_root G u.1 u.2)).trans
    (across.trans (reachable_from_root G v.1 v.2))

/-- Weighted degree of a vertex in the explicit finite adjacency matrix. -/
def weightedDegree {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool) (u : Vertex m) : ℝ :=
  ∑ v, weight G x u v

/-- Both edges incident to a named root have unit conductance. -/
theorem root_weightedDegree {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (hm : 0 < m) (s : Bool) : weightedDegree G x (s, root m) = 2 := by
  have entry (v : Vertex m) : weight G x (s, root m) v =
      if adjacent G (s, root m) v then 1 else 0 := by
    have h : matchingBit (s, root m) v = none := by
      rw [root_internal hm]
      cases v.2 <;> rfl
    simp [weight, adjacent, h]
  unfold weightedDegree
  simp only [entry, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (Finset.univ.filter (adjacent G (s, root m))).card = 2 by
    simpa [neighbors] using root_ports G hm s)

/-- A graph row has one parent and at most two children at an internal vertex, or one
parent, at most eight leaf neighbors and one matching edge at a leaf. -/
theorem ports_bound {m : ℕ} (G : LeafGraph (m+1))
    (leafCap : ∀ i, (Finset.univ.filter fun j => G.adjacent i j = true).card ≤ 8)
    (u : Vertex m) : (neighbors G u).length ≤ 10 := by
  let parents := Finset.univ.filter fun v : Vertex m => v.1 = u.1 ∧ parentOf v.2 u.2
  let children := Finset.univ.filter fun v : Vertex m => v.1 = u.1 ∧ parentOf u.2 v.2
  have parentCap : parents.card ≤ 1 := by
    apply Finset.card_le_one_iff.2
    intro v w hv hw
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    refine Prod.ext (hv'.1.trans hw'.1.symm) (heap_injective _ ?_)
    rcases hv'.2.2 with h | h <;> rcases hw'.2.2 with h' | h' <;> omega
  have childCap : children.card ≤ 2 := by
    let allowed : Finset ℕ := {2 * heap u.2 + 1, 2 * heap u.2 + 2}
    have hmaps : Set.MapsTo (fun v : Vertex m => heap v.2) children allowed := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2.2.2
      simpa [allowed] using h
    have hinj : Set.InjOn (fun v : Vertex m => heap v.2) children := by
      intro v hv w hw eq
      exact Prod.ext ((Finset.mem_filter.mp hv).2.1.trans (Finset.mem_filter.mp hw).2.1.symm)
        (heap_injective _ eq)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp [allowed])
  have row : (neighbors G u).length = (Finset.univ.filter (adjacent G u)).card := by
    simp [neighbors]
  rw [row]
  cases hnode : u.2 with
  | inl i =>
    have included : Finset.univ.filter (adjacent G u) ⊆ parents ∪ children := by
      intro v hv
      have vadj := (Finset.mem_filter.mp hv).2
      rcases vadj with ⟨same, child | parent | leaf⟩ | matching
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm, child⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm, parent⟩)
      · simp [hnode] at leaf
      · simp [matchingBit, hnode] at matching
    exact (Finset.card_le_card included).trans
      ((Finset.card_union_le _ _).trans (by omega))
  | inr i =>
    let lateral := (Finset.univ.filter fun j => G.adjacent i j = true).image
      (fun j => (u.1, Sum.inr j) : Fin (m+1) → Vertex m)
    let paired : Finset (Vertex m) := {(!u.1, Sum.inr i)}
    have included : Finset.univ.filter (adjacent G u) ⊆ (parents ∪ lateral) ∪ paired := by
      intro v hv
      have vadj := (Finset.mem_filter.mp hv).2
      rcases vadj with ⟨same, child | parent | leaf⟩ | matching
      · have index : heap u.2 = m + i.val := by simp [heap, hnode]
        have hi := child.1
        omega
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm, parent⟩))
      · cases hvn : v.2 with
        | inl j => simp [hnode, hvn] at leaf
        | inr j =>
          rw [hnode, hvn] at leaf
          change G.adjacent i j = true at leaf
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, leaf⟩,
              Prod.ext same hvn.symm⟩))
      · cases hvn : v.2 with
        | inl j => simp [matchingBit, hnode, hvn] at matching
        | inr j =>
          have named : u.1 ≠ v.1 ∧ i = j := by
            simpa [matchingBit, hnode, hvn, apply_ite] using matching
          have hs : (!u.1) = v.1 := by
            have different := named.1
            cases hu : u.1 <;> cases hv : v.1 <;> first | rfl | simp [hu, hv] at different
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr
            (Prod.ext hs.symm (hvn.trans (congrArg Sum.inr named.2.symm))))
    have capL : lateral.card ≤ 8 := Finset.card_image_le.trans (leafCap i)
    have capP : paired.card = 1 := Finset.card_singleton _
    exact (Finset.card_le_card included).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _ |>.trans (by omega)))

/-- A row has at most one matching neighbor. -/
theorem matching_degree {m : ℕ} (u : Vertex m) :
    (Finset.univ.filter fun v => (matchingBit u v).isSome = true).card ≤ 1 := by
  apply Finset.card_le_one_iff.2
  intro v w hv hw
  have hv' := (Finset.mem_filter.mp hv).2
  have hw' := (Finset.mem_filter.mp hw).2
  obtain ⟨s, u⟩ := u
  obtain ⟨t, v⟩ := v
  obtain ⟨r, w⟩ := w
  cases u with
  | inl i => simp [matchingBit] at hv'
  | inr i =>
    cases v with
    | inl j => simp [matchingBit] at hv'
    | inr j =>
      cases w with
      | inl k => simp [matchingBit] at hw'
      | inr k =>
        have h₁ : s ≠ t ∧ i = j := by simpa [matchingBit, apply_ite] using hv'
        have h₂ : s ≠ r ∧ i = k := by simpa [matchingBit, apply_ite] using hw'
        have hrs : t = r := by
          have ht := h₁.1
          have hr := h₂.1
          cases s <;> cases t <;> cases r <;> first | rfl | simp at ht hr
        exact Prod.ext hrs (congrArg Sum.inr (h₁.2.symm.trans h₂.2))

/-- The physical weighted degree has the explicit cap eleven. -/
theorem weighted_degree_bound {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (leafCap : ∀ i, (Finset.univ.filter fun j => G.adjacent i j = true).card ≤ 8)
    (u : Vertex m) : weightedDegree G x u ≤ 11 := by
  have perNeighbor (v : Vertex m) :
      weight G x u v ≤ (if adjacent G u v then 1 else 0) +
        (if (matchingBit u v).isSome then 1 else 0) := by
    cases h : matchingBit u v with
    | none => by_cases e : fixedEdge G u v <;> simp [weight, adjacent, h, e]
    | some i => cases hxi : x i <;> norm_num [weight, conductance, adjacent, h, hxi]
  have cardAdj : ((Finset.univ.filter (adjacent G u)).card : ℝ) ≤ 10 := by
    exact_mod_cast (show (Finset.univ.filter (adjacent G u)).card ≤ 10 by
      simpa [neighbors] using ports_bound G leafCap u)
  have cardMatch : ((Finset.univ.filter fun v => (matchingBit u v).isSome = true).card : ℝ) ≤ 1 := by
    exact_mod_cast matching_degree u
  unfold weightedDegree
  have summed := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Vertex m))) =>
    perNeighbor v
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at summed
  linarith

/-- The weighted Laplacian Rayleigh inequality for the constructed network, conditional only
on the simple leaf graph's degree and Poincaré bounds. The orthogonality condition in
potential coordinates is zero weighted mean. -/
theorem normalized_gap_of_leaf_gap {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (f : Vertex m → ℝ)
    (leafCap : ∀ i, (Finset.univ.filter fun j => G.adjacent i j = true).card ≤ 8)
    (leafGap : ∀ g : Fin (m+1) → ℝ,
      (∑ i, (g i - (∑ j, g j) / ((m+1 : ℕ) : ℝ)) ^ 2) ≤ 10 * G.energy g)
    (weightedOrth : ∑ v, weightedDegree G x v * f v = 0) :
    (1 / 1440 : ℝ) * (∑ v, weightedDegree G x v * f v ^ 2) ≤ energy G x f := by
  let d := weightedDegree G x
  have cap (v : Vertex m) : d v ≤ 12 := (weighted_degree_bound G x leafCap v).trans (by norm_num)
  obtain ⟨c, h⟩ := weighted_rayleigh G x f d cap leafGap
  have nonneg (u : Vertex m) : 0 ≤ d u := by
    apply Finset.sum_nonneg
    intro v _
    cases h : matchingBit u v with
    | none => by_cases e : fixedEdge G u v <;> simp [weight, h, e]
    | some i => cases hxi : x i <;> norm_num [weight, conductance, h, hxi]
  have expand : (∑ v, d v * (f v - c) ^ 2) =
      (∑ v, d v * f v ^ 2) - (2 * c) * (∑ v, d v * f v) + c ^ 2 * ∑ v, d v := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hnon : 0 ≤ c ^ 2 * ∑ v, d v :=
    mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun v _ => nonneg v)
  have hor : ∑ v, d v * f v = 0 := weightedOrth
  rw [expand, hor] at h
  change (1 / 1440 : ℝ) * (∑ v, d v * f v ^ 2) ≤ _
  linarith

/-- The diagonal contribution of the rank-one matching update affects only that edge. -/
theorem weight_flip_same {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (u v : Vertex m) (h : matchingBit u v ≠ some i) :
    weight G (Query.flip x i) u v = weight G x u v := by
  cases e : matchingBit u v with
  | none => simp [weight, e]
  | some j =>
    have hji : j ≠ i := fun eq => h (e.trans (congrArg some eq))
    simp [weight, e, Query.flip_apply_ne x hji]

/-- A positive conductance at the designated matching edge is exactly its hidden bit word. -/
theorem weight_matching {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool) (i : Fin (m+1)) :
    weight G x (false, Sum.inr i) (true, Sum.inr i) = conductance (x i) := by
  simp [weight, matchingBit]

/-- The two oriented matrix entries of a low-to-high flip increase by one. -/
theorem weight_matching_flip_low {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (i : Fin (m+1)) (low : x i = false) :
    weight G (Query.flip x i) (false, Sum.inr i) (true, Sum.inr i) -
      weight G x (false, Sum.inr i) (true, Sum.inr i) = 1 := by
  norm_num [weight_matching, Query.flip, conductance, low]

/-- The actual weighted graph Laplacian in pointwise incidence form. -/
def laplacian {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (φ : Vertex m → ℝ) (u : Vertex m) : ℝ :=
  ∑ v, weight G x u v * (φ u - φ v)

/-- The Laplacian quadratic form is the matrix Dirichlet energy: each orientation contributes
half of the weight times the squared voltage drop. -/
theorem laplacian_energy {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (φ : Vertex m → ℝ) :
    (∑ u, φ u * laplacian G x φ u) =
      (∑ u, ∑ v, weight G x u v * (φ u - φ v) ^ 2) / 2 := by
  let pair := fun u v => φ u * (weight G x u v * (φ u - φ v))
  have expand : (∑ u, φ u * laplacian G x φ u) = ∑ u, ∑ v, pair u v := by
    simp only [laplacian, Finset.mul_sum, pair]
  have perPair (u v : Vertex m) :
      pair u v + pair v u = weight G x u v * (φ u - φ v) ^ 2 := by
    dsimp [pair]
    rw [weight_symm G x v u]
    ring
  have energyTwice : (∑ u, ∑ v, weight G x u v * (φ u - φ v) ^ 2) =
      (∑ u, ∑ v, pair u v) + ∑ u, ∑ v, pair v u := by
    simp only [← perPair, Finset.sum_add_distrib]
  have switched : (∑ u, ∑ v, pair v u) = ∑ u, ∑ v, pair u v := Finset.sum_comm
  rw [expand, energyTwice, switched]
  ring

/-- Ohmic current through the matching from the false side to the true side. -/
def current {m : ℕ} (x : Fin (m+1) → Bool) (φ : Vertex m → ℝ) (i : Fin (m+1)) : ℝ :=
  conductance (x i) * (φ (false, Sum.inr i) - φ (true, Sum.inr i))

/-- Opposite-side conductances are the matching and nothing else. -/
theorem cross_weight {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Node m) :
    weight G x (false, u) (true, v) =
      match u, v with
      | .inr i, .inr j => if i = j then conductance (x i) else 0
      | _, _ => 0 := by
  cases u <;> cases v <;> simp [weight, matchingBit, fixedEdge]
  split <;> simp_all

/-- Kirchhoff's equation on the explicit graph implies that the matching carries one unit of net
flow. Cancellation uses the symmetry of all weights on the source side. -/
theorem unit_cut_of_laplacian {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (φ : Vertex m → ℝ)
    (solve : ∀ u, laplacian G x φ u =
      if u = (false, root m) then 1 else if u = (true, root m) then -1 else 0) :
    ∑ i, current x φ i = 1 := by
  let inside := fun u v : Node m => weight G x (false, u) (false, v) *
    (φ (false, u) - φ (false, v))
  let cross := fun u v : Node m => weight G x (false, u) (true, v) *
    (φ (false, u) - φ (true, v))
  have cancel : ∑ u, ∑ v, inside u v = 0 := by
    have antisym (u v : Node m) : inside v u = -inside u v := by
      unfold inside
      rw [weight_symm G x (false, v) (false, u)]
      ring
    have same : (∑ u, ∑ v, inside u v) = -(∑ u, ∑ v, inside u v) := by
      calc
        _ = ∑ u, ∑ v, inside v u := Finset.sum_comm
        _ = ∑ u, ∑ v, -inside u v := by
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => antisym u v
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  have crossSum (u : Node m) :
      (∑ v, cross u v) = match u with | .inl _ => 0 | .inr i => current x φ i := by
    cases u with
    | inl _ =>
      apply Finset.sum_eq_zero
      intro v _
      cases v <;> simp [cross, cross_weight]
    | inr i =>
      rw [Fintype.sum_sum_type]
      have left : (∑ j : Fin m, cross (Sum.inr i) (Sum.inl j)) = 0 := by
        simp [cross, cross_weight]
      rw [left, zero_add]
      simp [cross, cross_weight, current]
  have cut : (∑ u, ∑ v, cross u v) = ∑ i, current x φ i := by
    simp only [crossSum, Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
  have sumLap : (∑ u : Node m, laplacian G x φ (false, u)) = 1 := by
    simp [solve, Finset.sum_ite_eq']
  have total : (∑ u : Node m, laplacian G x φ (false, u)) =
      (∑ u, ∑ v, inside u v) + ∑ u, ∑ v, cross u v := by
    have splitSides (u : Node m) : laplacian G x φ (false, u) =
        (∑ v, inside u v) + ∑ v, cross u v := by
      unfold laplacian
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      exact add_comm (∑ v, cross u v) (∑ v, inside u v)
    simp only [splitSides, Finset.sum_add_distrib]
  rw [total, cancel, zero_add, cut] at sumLap
  exact sumLap

/-- Graph voltage readout at the two named terminals. -/
def voltage {m : ℕ} (φ : Vertex m → ℝ) : ℝ := φ (false, root m) - φ (true, root m)

/-- The main-window query bound for solutions of Kirchhoff's equation on the explicit graph.
The energy, resistance and rank-one flip estimates are the outstanding electrical hypotheses. -/
theorem query_lower_of_laplacian {m w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*) [Fintype (BitVec w)] [Fintype Work]
    (P : Query.Program (Address m) (BitVec w × Work) T) (hq : 4 ≤ m+1)
    (φ : (Fin (m+1) → Bool) → Vertex m → ℝ)
    (solve : ∀ x u, laplacian G x (φ x) u =
      if u = (false, root m) then 1 else if u = (true, root m) then -1 else 0)
    (energyBound : ∀ x, ∑ i, (current x (φ x) i) ^ 2 ≤ 2 / ((m+1 : ℕ) : ℝ))
    (voltageBound : ∀ x, voltage (φ x) < 2)
    (flipBound : ∀ x i, (current x (φ x) i) ^ 2 / 4 ≤
      |voltage (φ x) - voltage (φ (Query.flip x i))|)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (voltage (φ x)))
      (P.run (wordOracle G encode Work) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) :=
  query_lower_of_currents G encode Work P hq (fun x => voltage (φ x))
    (fun x => current x (φ x)) (fun x => unit_cut_of_laplacian G x (φ x) (solve x))
    energyBound voltageBound flipBound success

end QuantumAlgorithmResearch.SinglePairResistance.Direct

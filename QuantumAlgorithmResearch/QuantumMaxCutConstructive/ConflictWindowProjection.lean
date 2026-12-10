import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictCyclePositions
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteWindowCharging
set_option backward.isDefEq.respectTransparency false
/-!
# Copy-zero projections of actual conflict-cycle windows

Only comparison-tagged vertices in copy zero survive projection. In particular,
a ghost old vertex whose padded color is true is still discarded. The literal
projected windows are legal comparison subsets, and actual removed old edges
are charged to the two adjacent cycle positions.
-/

set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch MatchingConflictGraph RegularizedConflictCycles ConflictCyclePositions
open FiniteWindowCharging

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictWindowProjection

variable {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
variable {M N : Finset (Fin m)}

/-- The full tagged vertex type, retaining the copy index. -/
abbrev Vertex (M N : Finset (Fin m)) := ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4

/-- Data projection: both the comparison tag and copy zero are required. -/
def project (S : Finset (Vertex M N)) : Finset (Fin m) :=
  (S.filter (fun z => z.2 = 0 ∧ z.1.isRight)).image (fun z => edgeIndex z.1)

omit [DecidableEq V] in
/-- Membership in the projection names the actual comparison copy-zero vertex. -/
theorem mem_project (S : Finset (Vertex M N)) (f : Fin m) :
    f ∈ project S ↔ ∃ hf : f ∈ N, (Sum.inr ⟨f, hf⟩, (0 : Fin 4)) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨z, c⟩, hz, he⟩ := Finset.mem_image.mp h
    obtain ⟨hz, hc, ht⟩ := Finset.mem_filter.mp hz
    cases z with
    | inl e => simp at ht
    | inr g =>
      change g.val = f at he
      subst f
      change c = 0 at hc
      subst c
      exact ⟨g.property, hz⟩
  · rintro ⟨hf, h⟩
    exact Finset.mem_image.mpr ⟨(Sum.inr ⟨f, hf⟩, 0),
      Finset.mem_filter.mpr ⟨h, rfl, rfl⟩, rfl⟩

omit [DecidableEq V] in
theorem project_subset (S : Finset (Vertex M N)) : project S ⊆ N := by
  intro f hf
  exact ((mem_project S f).mp hf).choose

omit [DecidableEq V] in
theorem project_card_le (S : Finset (Vertex M N)) : (project S).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Project a literal subset of even cycle positions, without an oracle. -/
def window {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (S : Finset (Fin (half p))) : Finset (Fin m) := project (S.image (evenVertex p))

/-- Literal window membership, retaining the real tagged vertex. -/
theorem mem_window {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (S : Finset (Fin (half p))) (f : {f // f ∈ N}) :
    f.val ∈ window src dst p S ↔ ∃ i ∈ S, evenVertex p i = (Sum.inr f, 0) := by
  rw [window, mem_project]
  constructor
  · rintro ⟨hf, h⟩
    exact Finset.mem_image.mp h
  · intro h
    exact ⟨f.property, Finset.mem_image.mpr h⟩

theorem window_subset {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (S : Finset (Fin (half p))) : window src dst p S ⊆ N := project_subset _

theorem window_card_le {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (S : Finset (Fin (half p))) : (window src dst p S).card ≤ S.card :=
  (project_card_le _).trans Finset.card_image_le

theorem window_independent (hN : IndependentEdges src dst N) {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (S : Finset (Fin (half p))) : IndependentEdges src dst (window src dst p S) := by
  intro e he f hf hne
  exact hN e (window_subset src dst p S he) f (window_subset src dst p S hf) hne

/-- A real comparison edge at position j is selected exactly when j is selected. -/
theorem mem_window_at {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    (j : Fin (half p)) (f : {f // f ∈ N}) (hj : evenVertex p j = (Sum.inr f, 0))
    (S : Finset (Fin (half p))) : f.val ∈ window src dst p S ↔ j ∈ S := by
  rw [mem_window]
  constructor
  · rintro ⟨i, hi, he⟩
    have hij := evenVertex_injective (matchingColoring src dst M N) p hp (he.trans hj.symm)
    exact hij ▸ hi
  · intro h
    exact ⟨j, h, hj⟩

/-- The executable removed set charges only the two neighboring positions.
The selected even vertex must also be real, so only an implication is claimed. -/
theorem removed_window_imp (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    {a : Vertex M N} (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (hp : p.IsCycle) (j : Fin (half p)) (e : {e // e ∈ M})
    (hj : oddVertex p j = (Sum.inl e, 0)) (S : Finset (Fin (half p)))
    (he : e.val ∈ removed src dst M (window src dst p S)) : j ∈ S ∨ nextIndex j ∈ S := by
  obtain ⟨_, f, hf, ht⟩ := (mem_removed_iff src dst M _ e.val).mp he
  have hfN := window_subset src dst p S hf
  obtain ⟨i, hi, hpos⟩ := (mem_window src dst p S ⟨f, hfN⟩).mp hf
  have ha : (padded (MatchingConflictGraph.graph src dst M N)).Adj
      (oddVertex p j) (evenVertex p i) := by
    rw [hj, hpos, same_copy]
    exact ht
  have hdeg := (matching_padding_degree src dst M N hM hN (oddVertex p j)).le
  rcases (odd_neighbors (matchingColoring src dst M N) p hp j hdeg _).mp ha with h | h
  · exact Or.inl ((evenVertex_injective (matchingColoring src dst M N) p hp h) ▸ hi)
  · exact Or.inr ((evenVertex_injective (matchingColoring src dst M N) p hp h) ▸ hi)

/-- Removal by a window in a complete component cannot affect another component. -/
theorem removed_window_component {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent)
    (hverts : p.toSubgraph.verts = c.supp) (e : {e // e ∈ M})
    (S : Finset (Fin (half p)))
    (he : e.val ∈ removed src dst M (window src dst p S)) : (Sum.inl e, (0 : Fin 4)) ∈ c.supp := by
  obtain ⟨_, f, hf, ht⟩ := (mem_removed_iff src dst M _ e.val).mp he
  have hfN := window_subset src dst p S hf
  obtain ⟨i, _, hpos⟩ := (mem_window src dst p S ⟨f, hfN⟩).mp hf
  have hv : (Sum.inr (⟨f, hfN⟩ : {f // f ∈ N}), (0 : Fin 4)) ∈ c.supp := by
    rw [← hpos, ← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
    exact p.getVert_mem_support _
  apply c.mem_supp_of_adj_mem_supp hv
  apply SimpleGraph.Adj.symm
  rw [same_copy]
  exact ht

/-- Every projected real comparison vertex belongs to this complete component. -/
theorem window_component {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent)
    (hverts : p.toSubgraph.verts = c.supp) (f : {f // f ∈ N})
    (S : Finset (Fin (half p))) (hf : f.val ∈ window src dst p S) :
    (Sum.inr f, (0 : Fin 4)) ∈ c.supp := by
  obtain ⟨i, _, hi⟩ := (mem_window src dst p S f).mp hf
  rw [← hi, ← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
  exact p.getVert_mem_support _

/-- A real comparison edge in a true-anchored component has one even position. -/
theorem real_even_position {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    (ha : matchingColoring src dst M N a = true) (f : {f // f ∈ N})
    (hf : (Sum.inr f, (0 : Fin 4)) ∈ p.support) :
    ∃! j : Fin (half p), evenVertex p j = (Sum.inr f, 0) :=
  (even_position_iff (matchingColoring src dst M N) p hp _).mp
    ⟨hf, (real_comparison_color src dst M N f).trans ha.symm⟩

/-- A real old edge in the same component has one odd position. -/
theorem real_odd_position {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    (ha : matchingColoring src dst M N a = true) (e : {e // e ∈ M})
    (he : (Sum.inl e, (0 : Fin 4)) ∈ p.support) :
    ∃! j : Fin (half p), oddVertex p j = (Sum.inl e, 0) := by
  apply (odd_position_iff (matchingColoring src dst M N) p hp _).mp
  refine ⟨he, ?_⟩
  rw [real_old_color, ha]
  decide

/-- Projection preserves insertion multiplicity at every actual real position. -/
theorem window_multiplicity {I : Type*} [Fintype I] {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    (j : Fin (half p)) (f : {f // f ∈ N}) (hj : evenVertex p j = (Sum.inr f, 0))
    (S : I → Finset (Fin (half p))) :
    multiplicity (fun i => window src dst p (S i)) f.val = multiplicity S j := by
  unfold FiniteWindowCharging.multiplicity
  apply Finset.sum_congr rfl
  intro i _
  simp only [mem_window_at src dst p hp j f hj]

/-- Real cyclic windows inherit the exact k-fold coverage. -/
theorem cycle_window_coverage {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    [NeZero (half p)] {k : ℕ} (hk : k ≤ half p)
    (ha : matchingColoring src dst M N a = true) (f : {f // f ∈ N})
    (hf : (Sum.inr f, (0 : Fin 4)) ∈ p.support) :
    multiplicity (fun i => window src dst p (cycleWindow hk i)) f.val = k := by
  obtain ⟨j, hj, _⟩ := real_even_position src dst p hp ha f hf
  rw [window_multiplicity src dst p hp j f hj, cycle_multiplicity]

/-- Actual removals in a cyclic family inherit the k+1 gap bound, including wraparound. -/
theorem cycle_window_removals (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    {a : Vertex M N} (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (hp : p.IsCycle) [NeZero (half p)] {k : ℕ} (hk : k ≤ half p)
    (ha : matchingColoring src dst M N a = true) (e : {e // e ∈ M})
    (he : (Sum.inl e, (0 : Fin 4)) ∈ p.support) :
    multiplicity (fun i => removed src dst M (window src dst p (cycleWindow hk i))) e.val ≤ k + 1 := by
  obtain ⟨j, hj, _⟩ := real_odd_position src dst p hp ha e he
  rw [multiplicity_eq_card]
  apply (Finset.card_le_card (show (Finset.univ.filter (fun i =>
      e.val ∈ removed src dst M (window src dst p (cycleWindow hk i)))) ⊆ cycleGapHits hk j from ?_)).trans
    (cycleGapHits_card_le hk j)
  intro i hi
  have hh := removed_window_imp src dst hM hN p hp j e hj (cycleWindow hk i)
    (Finset.mem_filter.mp hi).2
  rw [nextIndex_eq_add_one] at hh
  rcases hh with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Short-component full windows also cover every real comparison edge k times. -/
theorem full_window_coverage {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a) (hp : p.IsCycle)
    (k : ℕ) (ha : matchingColoring src dst M N a = true) (f : {f // f ∈ N})
    (hf : (Sum.inr f, (0 : Fin 4)) ∈ p.support) :
    multiplicity (fun i => window src dst p (fullWindows (half p) k i)) f.val = k := by
  obtain ⟨j, hj, _⟩ := real_even_position src dst p hp ha f hf
  rw [window_multiplicity src dst p hp j f hj, fullWindows_multiplicity]

/-- Repeating the full projected component k times removes any old edge at most k times. -/
theorem full_window_removals {a : Vertex M N}
    (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (k : ℕ) (e : Fin m) :
    multiplicity (fun i => removed src dst M (window src dst p (fullWindows (half p) k i))) e ≤ k := by
  rw [multiplicity_eq_card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- Projected families have exact component-local coverage and no cross-component charge. -/
theorem family_component_counts (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    {a : Vertex M N} (p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a)
    (hp : p.IsCycle) (ha : matchingColoring src dst M N a = true)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent)
    (hverts : p.toSubgraph.verts = c.supp) (r k : ℕ) (S : Fin r → Finset (Fin (half p)))
    (hsize : ∀ i, (S i).card ≤ k) (hcover : ∀ j, multiplicity S j = k)
    (hgap : ∀ j, (Finset.univ.filter (fun i => j ∈ S i ∨ nextIndex j ∈ S i)).card ≤ k + 1) :
    (∀ i, IndependentEdges src dst (window src dst p (S i)) ∧ (window src dst p (S i)).card ≤ k) ∧
    (∀ f : {f // f ∈ N}, multiplicity (fun i => window src dst p (S i)) f.val =
      if (Sum.inr f, (0 : Fin 4)) ∈ c.supp then k else 0) ∧
    (∀ e : {e // e ∈ M}, multiplicity (fun i => removed src dst M (window src dst p (S i))) e.val ≤
      if (Sum.inl e, (0 : Fin 4)) ∈ c.supp then k + 1 else 0) := by
  classical
  refine ⟨fun i => ⟨window_independent src dst hN p (S i),
    (window_card_le src dst p (S i)).trans (hsize i)⟩, ?_, ?_⟩
  · intro f
    by_cases hf : (Sum.inr f, (0 : Fin 4)) ∈ c.supp
    · rw [if_pos hf]
      have hs : (Sum.inr f, (0 : Fin 4)) ∈ p.support := by
        rwa [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph] at hf
      obtain ⟨j, hj, _⟩ := real_even_position src dst p hp ha f hs
      rw [window_multiplicity src dst p hp j f hj]
      exact hcover j
    · rw [if_neg hf]
      have hn (i : Fin r) : f.val ∉ window src dst p (S i) :=
        fun h => hf (window_component src dst p c hverts f (S i) h)
      simp only [FiniteWindowCharging.multiplicity, hn, ↓reduceIte, Finset.sum_const_zero]
  · intro e
    by_cases he : (Sum.inl e, (0 : Fin 4)) ∈ c.supp
    · rw [if_pos he, multiplicity_eq_card]
      have hs : (Sum.inl e, (0 : Fin 4)) ∈ p.support := by
        rwa [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph] at he
      obtain ⟨j, hj, _⟩ := real_odd_position src dst p hp ha e hs
      apply (Finset.card_le_card (show (Finset.univ.filter (fun i =>
        e.val ∈ removed src dst M (window src dst p (S i)))) ⊆
          Finset.univ.filter (fun i => j ∈ S i ∨ nextIndex j ∈ S i) from ?_)).trans (hgap j)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        removed_window_imp src dst hM hN p hp j e hj (S i) (Finset.mem_filter.mp hi).2⟩
    · rw [if_neg he]
      have hn (i : Fin r) : e.val ∉ removed src dst M (window src dst p (S i)) :=
        fun h => he (removed_window_component src dst p c hverts e (S i) h)
      simp only [FiniteWindowCharging.multiplicity, hn, ↓reduceIte, Finset.sum_const_zero, le_refl]

/-- Every actual padded component has a true-colored anchor, including ghost-only components. -/
theorem component_true_anchor (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent) :
    ∃ a ∈ c.supp, matchingColoring src dst M N a = true := by
  obtain ⟨a, ha⟩ := c.nonempty_supp
  by_cases ht : matchingColoring src dst M N a = true
  · exact ⟨a, ha, ht⟩
  · have hd := matching_padding_degree src dst M N hM hN a
    obtain ⟨b, hab⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp (by omega :
      0 < (padded (MatchingConflictGraph.graph src dst M N)).degree a)
    refine ⟨b, c.mem_supp_of_adj_mem_supp ha hab, ?_⟩
    have hn := matching_padding_color src dst M N a b hab
    change matchingColoring src dst M N a ≠ matchingColoring src dst M N b at hn
    cases he : matchingColoring src dst M N b
    · cases hca : matchingColoring src dst M N a <;> simp_all
    · rfl

/-- A finite projected family for every component of the actual two-matching conflict graph.
No cycle, parity, coloring, coordinate, projection-count, or degree certificate is input. -/
theorem component_cover (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (k : ℕ) (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent) :
    ∃ r : ℕ, ∃ C : Fin r → Finset (Fin m),
      (∀ i, IndependentEdges src dst (C i) ∧ (C i).card ≤ k) ∧
      (∀ f : {f // f ∈ N}, multiplicity C f.val =
        if (Sum.inr f, (0 : Fin 4)) ∈ c.supp then k else 0) ∧
      (∀ e : {e // e ∈ M}, multiplicity (fun i => removed src dst M (C i)) e.val ≤
        if (Sum.inl e, (0 : Fin 4)) ∈ c.supp then k + 1 else 0) := by
  classical
  obtain ⟨a, ha, ht⟩ := component_true_anchor src dst hM hN c
  obtain ⟨p, hp, hverts⟩ := matching_component_cycle src dst M N hM hN c a ha
  have hpos := half_ge_two (matchingColoring src dst M N) p hp
  letI : NeZero (half p) := ⟨by omega⟩
  by_cases hk : k ≤ half p
  · refine ⟨half p, fun i => window src dst p (cycleWindow hk i), ?_⟩
    apply family_component_counts src dst hM hN p hp ht c hverts (half p) k (cycleWindow hk)
    · intro i
      exact (cycleWindow_card hk i).le
    · exact cycle_multiplicity hk
    · intro j
      have he : Finset.univ.filter (fun i => j ∈ cycleWindow hk i ∨ nextIndex j ∈ cycleWindow hk i) =
          cycleGapHits hk j := by
        ext i
        simp only [cycleGapHits, cycleHits, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, nextIndex_eq_add_one]
      rw [he]
      exact cycleGapHits_card_le hk j
  · refine ⟨k, fun i => window src dst p (fullWindows (half p) k i), ?_⟩
    apply family_component_counts src dst hM hN p hp ht c hverts k k (fullWindows (half p) k)
    · exact fullWindows_card_le (half p) k (by omega)
    · exact fullWindows_multiplicity (half p) k
    · intro j
      exact (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictWindowProjection

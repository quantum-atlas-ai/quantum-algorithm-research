import QuantumAlgorithmResearch.QuantumMaxCutConstructive.BoundedMatchingSearch
import Mathlib.Combinatorics.SimpleGraph.Bipartite
set_option backward.isDefEq.respectTransparency false
/-!
# Actual matching exchanges as a bipartite conflict graph

Old and comparison edge indices are distinct tagged vertices, including a
common edge present in both matchings. Touch includes equality as well as
ordinary edge adjacency, exactly matching the executable removal rule.
Each matching can use an endpoint at most once, so all conflict degrees
are at most two. No path/cycle decomposition or general cover is assumed
or proved here.
-/

set_option autoImplicit false
open scoped BigOperators
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingConflictGraph

variable {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)

/-- Sharing an endpoint includes an edge touching itself. -/
def Touch (e f : Fin m) : Prop :=
  src e = src f ∨ src e = dst f ∨ dst e = src f ∨ dst e = dst f

instance touchDecidable (e f : Fin m) : Decidable (Touch src dst e f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

omit [DecidableEq V] in
theorem touch_iff (e f : Fin m) :
    Touch src dst e f ↔ e = f ∨ EdgeAdjacent src dst e f := by
  constructor
  · intro h
    by_cases he : e = f
    · exact Or.inl he
    · exact Or.inr ⟨he, h⟩
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact h.2

omit [DecidableEq V] in
theorem touch_symm : Symmetric (Touch src dst) := by
  intro e f h
  rcases (touch_iff src dst e f).mp h with rfl | h
  · exact Or.inl rfl
  · exact (touch_iff src dst f e).mpr (Or.inr (edgeAdjacent_symm src dst h))

/-- The program's actual removed set, including common old/inserted edges. -/
theorem mem_removed_iff (M K : Finset (Fin m)) (e : Fin m) :
    e ∈ removed src dst M K ↔ e ∈ M ∧ ∃ f ∈ K, Touch src dst e f := by
  classical
  simp only [removed, Finset.mem_filter]
  constructor
  · rintro ⟨he, hh⟩
    push Not at hh
    obtain ⟨f, hf, hh⟩ := hh
    refine ⟨he, f, hf, (touch_iff src dst e f).mpr ?_⟩
    by_cases heq : e = f
    · exact Or.inl heq
    · exact Or.inr (hh heq)
  · rintro ⟨he, f, hf, ht⟩
    refine ⟨he, ?_⟩
    intro hall
    have hh := hall f hf
    rcases (touch_iff src dst e f).mp ht with h | h
    · exact hh.1 h
    · exact hh.2 h

/-- A matching contains at most one edge incident to a given vertex. -/
theorem incident_card_le_one (N : Finset (Fin m))
    (hN : IndependentEdges src dst N) (v : V) :
    (N.filter (fun f => v = src f ∨ v = dst f)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  have he' := Finset.mem_filter.mp he
  have hf' := Finset.mem_filter.mp hf
  by_contra hne
  apply hN e he'.1 f hf'.1 hne
  refine ⟨hne, ?_⟩
  rcases he'.2 with he | he <;> rcases hf'.2 with hf | hf
  · exact Or.inl (he.symm.trans hf)
  · exact Or.inr (Or.inl (he.symm.trans hf))
  · exact Or.inr (Or.inr (Or.inl (he.symm.trans hf)))
  · exact Or.inr (Or.inr (Or.inr (he.symm.trans hf)))

/-- A fixed edge touches at most two members of any actual matching. -/
theorem touching_card_le_two (N : Finset (Fin m))
    (hN : IndependentEdges src dst N) (e : Fin m) :
    (N.filter (Touch src dst e)).card ≤ 2 := by
  have hs : N.filter (Touch src dst e) ⊆
      N.filter (fun f => src e = src f ∨ src e = dst f) ∪
      N.filter (fun f => dst e = src f ∨ dst e = dst f) := by
    intro f hf
    have hh := Finset.mem_filter.mp hf
    rcases hh.2 with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh.1, Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh.1, Or.inr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh.1, Or.inl h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh.1, Or.inr h⟩)
  have h1 := incident_card_le_one src dst N hN (src e)
  have h2 := incident_card_le_one src dst N hN (dst e)
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  omega

/-- Two tagged copies of edge sets form a simple conflict graph. A common
edge is one vertex on each side and the two copies really are adjacent. -/
def graph (M N : Finset (Fin m)) : SimpleGraph ({e // e ∈ M} ⊕ {f // f ∈ N}) where
  Adj a b := match a, b with
    | Sum.inl e, Sum.inr f => Touch src dst e.val f.val
    | Sum.inr f, Sum.inl e => Touch src dst e.val f.val
    | _, _ => False
  symm := ⟨by
    intro a b
    cases a <;> cases b <;> exact id⟩
  loopless := ⟨by
    intro a
    cases a <;> exact not_false⟩

instance graphDecidable (M N : Finset (Fin m)) : DecidableRel (graph src dst M N).Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [graph] <;> infer_instance

omit [DecidableEq V] in
/-- Graph neighbors always cross the literal tag partition. -/
theorem graph_bipartite (M N : Finset (Fin m)) :
    (graph src dst M N).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
  constructor
  · exact Set.disjoint_left.mpr (by rintro x ⟨a, rfl⟩ ⟨b, h⟩; cases h)
  · intro a b hab
    cases a <;> cases b
    · exact hab.elim
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact hab.elim

/-- Edge index projection, used only where adjacency fixes the opposite tag. -/
def edgeIndex {M N : Finset (Fin m)} : ({e // e ∈ M} ⊕ {f // f ∈ N}) → Fin m :=
  Sum.elim Subtype.val Subtype.val

/-- Projection cannot merge two neighbors of a fixed vertex, even when the
old and comparison sets overlap. -/
theorem edgeIndex_injOn_neighbors (M N : Finset (Fin m))
    (v : {e // e ∈ M} ⊕ {f // f ∈ N}) :
    Set.InjOn (edgeIndex (M := M) (N := N)) ((graph src dst M N).neighborFinset v) := by
  intro a ha b hb h
  change a ∈ (graph src dst M N).neighborFinset v at ha
  change b ∈ (graph src dst M N).neighborFinset v at hb
  simp only [SimpleGraph.mem_neighborFinset] at ha hb
  cases v with
  | inl v =>
    cases a with
    | inl a => exact ha.elim
    | inr a =>
      cases b with
      | inl b => exact hb.elim
      | inr b => exact congrArg Sum.inr (Subtype.ext h)
  | inr v =>
    cases a with
    | inr a => exact ha.elim
    | inl a =>
      cases b with
      | inr b => exact hb.elim
      | inl b => exact congrArg Sum.inl (Subtype.ext h)

/-- Every vertex of the conflict graph has degree at most two, directly from
the two actual independent edge sets. No external degree certificate. -/
theorem degree_le_two (M N : Finset (Fin m))
    (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (v : {e // e ∈ M} ⊕ {f // f ∈ N}) :
    (graph src dst M N).degree v ≤ 2 := by
  have hi := edgeIndex_injOn_neighbors src dst M N v
  have hc : (graph src dst M N).degree v =
      ((graph src dst M N).neighborFinset v |>.image edgeIndex).card := by
    exact (Finset.card_image_of_injOn hi).symm
  rw [hc]
  cases v with
  | inl e =>
    have hs : ((graph src dst M N).neighborFinset (Sum.inl e)).image edgeIndex ⊆
        N.filter (Touch src dst e.val) := by
      intro f hf
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
      cases x with
      | inl a => exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).elim
      | inr b => exact Finset.mem_filter.mpr ⟨b.property, (SimpleGraph.mem_neighborFinset _ _ _).mp hx⟩
    exact (Finset.card_le_card hs).trans (touching_card_le_two src dst N hN e.val)
  | inr f =>
    have hs : ((graph src dst M N).neighborFinset (Sum.inr f)).image edgeIndex ⊆
        M.filter (Touch src dst f.val) := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      cases x with
      | inr b => exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).elim
      | inl a =>
        exact Finset.mem_filter.mpr ⟨a.property, touch_symm src dst ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)⟩
    exact (Finset.card_le_card hs).trans (touching_card_le_two src dst M hM f.val)

/-- Actual removal by a comparison subset is exactly adjacency to one of
that subset's tagged vertices. This includes equality/common-edge removal. -/
theorem removed_iff_graph (M N K : Finset (Fin m)) (hK : K ⊆ N) (e : Fin m) (he : e ∈ M) :
    e ∈ removed src dst M K ↔
      ∃ f : {f // f ∈ K}, (graph src dst M N).Adj
        (Sum.inl ⟨e, he⟩) (Sum.inr ⟨f.val, hK f.property⟩) := by
  rw [mem_removed_iff]
  simp only [he, true_and]
  constructor
  · rintro ⟨f, hf, ht⟩
    exact ⟨⟨f, hf⟩, ht⟩
  · rintro ⟨⟨f, hf⟩, ht⟩
    exact ⟨f, hf, ht⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingConflictGraph

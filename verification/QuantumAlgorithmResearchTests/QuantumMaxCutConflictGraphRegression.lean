import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingConflictGraph
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open SimpleGraphProjectorGeometry IndependentMatchingBridge GeneralGraphStateRounding
open BoundedMatchingSearch MatchingConflictGraph

-- Equality is an actual conflict, although EdgeAdjacent deliberately
-- excludes equal edge indices. This distinction preserves common edges.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V) (e f : Fin m) :
    Touch src dst e f ↔ e = f ∨ EdgeAdjacent src dst e f := touch_iff src dst e f

-- Literal bridge to the executed removal filter; not a replacement relation.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (M K : Finset (Fin m)) (e : Fin m) :
    e ∈ removed src dst M K ↔ e ∈ M ∧ ∃ f ∈ K, Touch src dst e f :=
  mem_removed_iff src dst M K e

example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (N : Finset (Fin m)) (hN : IndependentEdges src dst N) (e : Fin m) :
    (N.filter (Touch src dst e)).card ≤ 2 := touching_card_le_two src dst N hN e

-- General tagged graph type. The degree bound is derived from the two
-- actual independent sets, with no supplied degree or layout certificate.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (M N : Finset (Fin m)) (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N) :
    (MatchingConflictGraph.graph src dst M N).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      ∀ v : {e // e ∈ M} ⊕ {f // f ∈ N}, (MatchingConflictGraph.graph src dst M N).degree v ≤ 2 :=
  ⟨graph_bipartite src dst M N, degree_le_two src dst M N hM hN⟩

-- Exact actual removed/tagged-neighbor equivalence with all membership
-- hypotheses visible. Shared old/new indices require no special exception.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (M N K : Finset (Fin m)) (hK : K ⊆ N) (e : Fin m) (he : e ∈ M) :
    e ∈ removed src dst M K ↔
      ∃ f : {f // f ∈ K}, (MatchingConflictGraph.graph src dst M N).Adj
        (Sum.inl ⟨e, he⟩) (Sum.inr ⟨f.val, hK f.property⟩) :=
  removed_iff_graph src dst M N K hK e he

private def pathSrc : Fin 3 → Fin 4 := ![0, 1, 2]
private def pathDst : Fin 3 → Fin 4 := ![1, 2, 3]
private def old : Finset (Fin 3) := {1}
private def comparator : Finset (Fin 3) := {0, 2}

-- The central old edge has two different comparison neighbors.
example : (MatchingConflictGraph.graph pathSrc pathDst old comparator).degree
    (Sum.inl ⟨1, by decide⟩) = 2 := by
  decide +kernel

-- A common edge is a real cross-tag neighbor, not an isolated vertex.
example :
    (MatchingConflictGraph.graph pathSrc pathDst ({0} : Finset (Fin 3)) {0}).Adj
      (Sum.inl ⟨0, by decide⟩) (Sum.inr ⟨0, by decide⟩) ∧
    ¬ EdgeAdjacent pathSrc pathDst 0 0 := by
  decide +kernel

example : (MatchingConflictGraph.graph pathSrc pathDst ({0} : Finset (Fin 3)) {0}).degree
    (Sum.inl ⟨0, by decide⟩) = 1 := by
  decide +kernel

-- Literal common-edge removal and the nonconflicting endpoint case.
example : 0 ∈ removed pathSrc pathDst ({0, 2} : Finset (Fin 3)) {0} ∧
    2 ∉ removed pathSrc pathDst ({0, 2} : Finset (Fin 3)) {0} := by
  decide +kernel

-- Empty matching sides still yield well-defined finite graphs.
example (v : {e : Fin 0 // e ∈ (∅ : Finset (Fin 0))} ⊕
    {e : Fin 0 // e ∈ (∅ : Finset (Fin 0))}) :
    (MatchingConflictGraph.graph (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 ∅ ∅).degree v ≤ 2 := by
  exact degree_le_two _ _ ∅ ∅ (independentEdges_empty _ _) (independentEdges_empty _ _) v

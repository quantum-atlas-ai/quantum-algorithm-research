import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RegularizedConflictCycles
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding BoundedMatchingSearch MatchingConflictGraph
open RegularizedConflictCycles

-- All literal copy ports compensate the original 0/1/2 degree cases.
example (d : ℕ) (hd : d ≤ 2) (c : Fin 4) : (ports d).degree c = 2 - d := ports_degree d hd c
example (d : ℕ) (c e : Fin 4) (h : (ports d).Adj c e) : copyParity c ≠ copyParity e :=
  ports_color d c e h

-- Same-copy preservation is exact and needs no original degree bound.
example {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (x y : X) (c : Fin 4) : (padded G).Adj (x, c) (y, c) ↔ G.Adj x y := same_copy G x y c

example {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ 2) :
    (padded G).IsCycles ∧ ∀ a : X × Fin 4, (padded G).degree a = 2 :=
  ⟨padded_isCycles G hdeg, padded_degree_two G hdeg⟩

-- Literal actual-matching degree and bipartition types: no supplied
-- padded-degree, coloring or IsCycles certificate is an input.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (M N : Finset (Fin m)) (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N) :
    (∀ a : ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4,
      (padded (MatchingConflictGraph.graph src dst M N)).degree a = 2) ∧
    (padded (MatchingConflictGraph.graph src dst M N)).IsBipartiteWith
      {a | paddedColor (matchingColor M N) a = false}
      {a | paddedColor (matchingColor M N) a = true} :=
  ⟨matching_padding_degree src dst M N hM hN, matching_padding_bipartite src dst M N⟩

-- Complete component cycle conclusion from actual matching independence.
-- It is a genuine IsCycle with all component vertices, not just a closed walk.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (M N : Finset (Fin m)) (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent)
    (a : ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4) (ha : a ∈ c.supp) :
    ∃ p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp := matching_component_cycle src dst M N hM hN c a ha

-- Actual computed solver supplies its own legality; only the comparator
-- index and chosen component membership are given.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (k : ℕ) (j : GraphMatchingIndex src dst)
    (c : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).ConnectedComponent)
    (a : ({e // e ∈ solve src dst w k} ⊕ {f // f ∈ j.val}) × Fin 4) (ha : a ∈ c.supp) :
    ∃ p : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp := solver_component_cycle src dst w k j c a ha

-- Direct kernel checks of the actual fixed port graphs and padded data.
example : ∀ c : Fin 4, (ports 3).degree c = 0 := by decide +kernel
example : (ports 0).Adj 0 3 ∧ ¬ (ports 1).Adj 0 3 ∧ (ports 1).Adj 2 3 := by decide +kernel

private def singleSrc : Fin 1 → Fin 2 := fun _ => 0
private def singleDst : Fin 1 → Fin 2 := fun _ => 1
private def common : Finset (Fin 1) := {0}

-- A common old/comparison edge has original degree one and gains its
-- copy-pair port, retaining the same-copy original conflict.
example :
    (padded (MatchingConflictGraph.graph singleSrc singleDst common common)).degree
      (Sum.inl ⟨0, by decide⟩, 0) = 2 := by
  decide +kernel

example :
    (padded (MatchingConflictGraph.graph singleSrc singleDst common common)).Adj
      (Sum.inl ⟨0, by decide⟩, 0) (Sum.inr ⟨0, by decide⟩, 0) ∧
    (padded (MatchingConflictGraph.graph singleSrc singleDst common common)).Adj
      (Sum.inl ⟨0, by decide⟩, 0) (Sum.inl ⟨0, by decide⟩, 1) := by
  decide +kernel

-- Copy 1 of an old-tag vertex has comparison color. It remains a ghost;
-- the future weight/window projection must inspect copy 0 explicitly.
example : paddedColor (matchingColor common common) (Sum.inl ⟨0, by decide⟩, 0) = false ∧
    paddedColor (matchingColor common common) (Sum.inl ⟨0, by decide⟩, 1) = true := by
  decide +kernel

-- An unopposed comparison edge is originally isolated and receives a C4.
example :
    (padded (MatchingConflictGraph.graph singleSrc singleDst (∅ : Finset (Fin 1)) common)).degree
      (Sum.inr ⟨0, by decide⟩, 0) = 2 := by
  decide +kernel

private def pathSrc : Fin 3 → Fin 4 := ![0, 1, 2]
private def pathDst : Fin 3 → Fin 4 := ![1, 2, 3]
private def old : Finset (Fin 3) := {1}
private def comparator : Finset (Fin 3) := {0, 2}

-- A genuine original degree-two vertex receives no vertical edge.
example : ¬ (padded (MatchingConflictGraph.graph pathSrc pathDst old comparator)).Adj
    (Sum.inl ⟨1, by decide⟩, 0) (Sum.inl ⟨1, by decide⟩, 1) := by
  decide +kernel

example (a : Fin 0 × Fin 4) : (padded (⊥ : SimpleGraph (Fin 0))).degree a = 2 := by
  exact padded_degree_two _ (by intro x; exact Fin.elim0 x) a

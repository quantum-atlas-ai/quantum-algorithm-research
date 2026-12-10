import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictCyclePositions
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding BoundedMatchingSearch MatchingConflictGraph
open RegularizedConflictCycles ConflictCyclePositions

-- Closed-walk parity and prefix colors are derived from a proper coloring.
example {X : Type*} {G : SimpleGraph X} (col : G.Coloring Bool) {a : X} (p : G.Walk a a) :
    Even p.length := closed_even col p
example {X : Type*} {G : SimpleGraph X} (col : G.Coloring Bool) {a b : X}
    (p : G.Walk a b) (i : ℕ) (hi : i ≤ p.length) :
    col (p.getVert i) = col a ↔ Even i := color_getVert_iff_even col p i hi

-- Complete two-sided unique positions, not just equal cardinalities.
example {X : Type*} {G : SimpleGraph X} (col : G.Coloring Bool) {a : X}
    (p : G.Walk a a) (hp : p.IsCycle) :
    p.length = 2 * half p ∧ 2 ≤ half p ∧
      (∀ v, (v ∈ p.support ∧ col v = col a) ↔ ∃! i : Fin (half p), evenVertex p i = v) ∧
      (∀ v, (v ∈ p.support ∧ col v ≠ col a) ↔ ∃! i : Fin (half p), oddVertex p i = v) :=
  ⟨length_eq_two_half col p, half_ge_two col p hp, even_position_iff col p hp, odd_position_iff col p hp⟩

example {t : ℕ} [NeZero t] (i : Fin t) : nextIndex i = i + 1 := nextIndex_eq_add_one i

-- The neighbor statement uses an explicit degree bound here. The actual
-- solver consumer below derives it internally from the proved padding.
example {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X} [DecidableRel G.Adj]
    (col : G.Coloring Bool) {a : X} (p : G.Walk a a) (hp : p.IsCycle)
    (i : Fin (half p)) (hdeg : G.degree (oddVertex p i) ≤ 2) (v : X) :
    G.Adj (oddVertex p i) v ↔ v = evenVertex p i ∨ v = evenVertex p (nextIndex i) :=
  odd_neighbors col p hp i hdeg v

-- Literal full positional type of the actual computed matching component.
-- No cycle/parity/coordinate/degree/coloring certificate is an input.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
    (w : Fin m → ℕ) (k : ℕ) (j : GraphMatchingIndex src dst)
    (c : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).ConnectedComponent)
    (a : ({e // e ∈ solve src dst w k} ⊕ {f // f ∈ j.val}) × Fin 4) (ha : a ∈ c.supp) :
    let col := paddedColor (matchingColor (solve src dst w k) j.val)
    ∃ p : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp ∧ Even p.length ∧
      p.length = 2 * half p ∧ 2 ≤ half p ∧
      (∀ v, (v ∈ c.supp ∧ col v = col a) ↔ ∃! i : Fin (half p), evenVertex p i = v) ∧
      (∀ v, (v ∈ c.supp ∧ col v ≠ col a) ↔ ∃! i : Fin (half p), oddVertex p i = v) ∧
      (∀ i : Fin (half p), ∀ v,
        (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Adj (oddVertex p i) v ↔
          v = evenVertex p i ∨ v = evenVertex p (nextIndex i)) :=
  solver_component_positions src dst w k j c a ha

-- Copy-zero tag colors anchor even comparison and odd old positions.
example {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V) (M N : Finset (Fin m))
    (f : {f // f ∈ N}) (e : {e // e ∈ M}) :
    matchingColoring src dst M N (Sum.inr f, 0) = true ∧
      matchingColoring src dst M N (Sum.inl e, 0) = false :=
  ⟨real_comparison_color src dst M N f, real_old_color src dst M N e⟩

private def square : cyclePorts.Walk 0 0 :=
  SimpleGraph.Walk.cons (show cyclePorts.Adj 0 1 by decide)
    (SimpleGraph.Walk.cons (show cyclePorts.Adj 1 2 by decide)
      (SimpleGraph.Walk.cons (show cyclePorts.Adj 2 3 by decide)
        (SimpleGraph.Walk.cons (show cyclePorts.Adj 3 0 by decide) SimpleGraph.Walk.nil)))

private def squareColor : cyclePorts.Coloring Bool :=
  SimpleGraph.Coloring.mk copyParity (fun {_ _} h => ports_color 0 _ _ h)

private theorem square_cycle : square.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro h
    have he := congrArg (fun q : cyclePorts.Walk 0 0 => q.length) h
    change 4 = 0 at he
    omega
  · decide +kernel

private instance : NeZero (half square) := ⟨by decide +kernel⟩

-- Direct kernel checks of actual walk coordinates and the closing successor.
example : square.length = 4 ∧ half square = 2 := by decide +kernel
example : evenVertex square 0 = 0 ∧ evenVertex square 1 = 2 ∧
    oddVertex square 0 = 1 ∧ oddVertex square 1 = 3 := by decide +kernel
example : nextIndex (1 : Fin 2) = 0 ∧ nextIndex (0 : Fin 1) = 0 := by decide +kernel
example : squareColor (evenVertex square 1) = squareColor 0 ∧
    squareColor (oddVertex square 1) ≠ squareColor 0 := by decide +kernel

-- Symbolic theorem consumer verifies the actual wraparound neighbors 2/0.
example (v : Fin 4) : cyclePorts.Adj (oddVertex square 1) v ↔
    v = evenVertex square 1 ∨ v = evenVertex square (nextIndex 1) :=
  odd_neighbors squareColor square square_cycle 1 (by decide) v

example : ∃! i : Fin (half square), evenVertex square i = 2 := by
  unfold ExistsUnique
  decide +kernel
example : ∃! i : Fin (half square), oddVertex square i = 3 := by
  unfold ExistsUnique
  decide +kernel

-- Closed nil walks satisfy parity but are excluded by IsCycle; the actual
-- component consumer derives half≥2 and does not admit a zero-width coordinate.
example : half (SimpleGraph.Walk.nil : cyclePorts.Walk 0 0) = 0 := rfl

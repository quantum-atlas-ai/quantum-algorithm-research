import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingConflictGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
set_option backward.isDefEq.respectTransparency false
/-!
# Four-copy regularization of the actual conflict graph

Degree-zero fibers receive a four-cycle, degree-one fibers two disjoint
pairs, and degree-two fibers no vertical edges. Original horizontal edges
are retained in all copies. The intended weight projection retains only copy 0;
this module proves graph and component-cycle facts, not projection
of weighted windows or a complete matching approximation ratio.
-/

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding BoundedMatchingSearch MatchingConflictGraph

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RegularizedConflictCycles

/-- Two vertical neighbors for an isolated original vertex. -/
def cyclePorts : SimpleGraph (Fin 4) where
  Adj c d := c + 1 = d ∨ d + 1 = c
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel cyclePorts.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- One vertical neighbor for a degree-one original vertex. -/
def pairPorts : SimpleGraph (Fin 4) where
  Adj c d := c.val / 2 = d.val / 2 ∧ c ≠ d
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro c; simp⟩

instance : DecidableRel pairPorts.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def ports : ℕ → SimpleGraph (Fin 4)
  | 0 => cyclePorts
  | 1 => pairPorts
  | _ + 2 => ⊥

instance portsDecidable (d : ℕ) : DecidableRel (ports d).Adj :=
  match d with
  | 0 => inferInstanceAs (DecidableRel cyclePorts.Adj)
  | 1 => inferInstanceAs (DecidableRel pairPorts.Adj)
  | _ + 2 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 4)).Adj)

/-- Explicit finite copy parity, with no external coloring oracle. -/
def copyParity : Fin 4 → Bool := ![false, true, false, true]

theorem ports_degree (d : ℕ) (hd : d ≤ 2) (c : Fin 4) :
    (ports d).degree c = 2 - d := by
  interval_cases d <;> revert c <;> decide +kernel

theorem ports_color (d : ℕ) (c e : Fin 4) (h : (ports d).Adj c e) :
    copyParity c ≠ copyParity e := by
  have hc : ∀ c e : Fin 4, cyclePorts.Adj c e → copyParity c ≠ copyParity e := by decide +kernel
  have hp : ∀ c e : Fin 4, pairPorts.Adj c e → copyParity c ≠ copyParity e := by decide +kernel
  cases d with
  | zero => exact hc c e h
  | succ d =>
    cases d with
    | zero => exact hp c e h
    | succ d => exact h.elim

section Graph
variable {X : Type*} [Fintype X] [DecidableEq X]
variable (G : SimpleGraph X) [DecidableRel G.Adj]

/-- Four actual copies and the degree-dependent vertical ports. -/
def padded : SimpleGraph (X × Fin 4) where
  Adj a b := (a.2 = b.2 ∧ G.Adj a.1 b.1) ∨
    (a.1 = b.1 ∧ (ports (G.degree a.1)).Adj a.2 b.2)
  symm := ⟨by
    rintro ⟨x, c⟩ ⟨y, d⟩ (⟨hc, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨hc.symm, h.symm⟩
    · exact Or.inr ⟨rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨x, c⟩ (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h⟩

instance paddedDecidable : DecidableRel (padded G).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

omit [DecidableEq X] in
/-- No horizontal conflict is added or deleted, in particular in copy 0. -/
theorem same_copy (x y : X) (c : Fin 4) :
    (padded G).Adj (x, c) (y, c) ↔ G.Adj x y := by
  simp [padded]

/-- Literal horizontal/vertical decomposition of the actual neighbor set. -/
theorem padded_neighbors (x : X) (c : Fin 4) :
    (padded G).neighborFinset (x, c) =
      (G.neighborFinset x).image (fun y => (y, c)) ∪
      ((ports (G.degree x)).neighborFinset c).image (fun d => (x, d)) := by
  ext a
  rcases a with ⟨y, d⟩
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
  constructor
  · rintro (⟨hc, hg⟩ | ⟨rfl, hp⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hg,
        Prod.ext rfl hc⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨d, (SimpleGraph.mem_neighborFinset _ _ _).mpr hp, rfl⟩)
  · rintro (hh | hv)
    · obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hh
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩
    · obtain ⟨e, he, h⟩ := Finset.mem_image.mp hv
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp he⟩

/-- Horizontal and vertical neighbors cannot overlap: the original graph
has no loop at x, and vertical neighbors have first coordinate x. -/
theorem neighbors_disjoint (x : X) (c : Fin 4) :
    Disjoint ((G.neighborFinset x).image (fun y => (y, c)))
      (((ports (G.degree x)).neighborFinset c).image (fun d => (x, d))) := by
  apply Finset.disjoint_left.mpr
  intro a hh hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hv
  have he : x = y := congrArg Prod.fst hd
  have hg := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
  rw [← he] at hg
  simp at hg

/-- Actual padded degree is the sum of its horizontal and vertical degrees. -/
theorem padded_degree_sum (x : X) (c : Fin 4) :
    (padded G).degree (x, c) = G.degree x + (ports (G.degree x)).degree c := by
  change ((padded G).neighborFinset (x, c)).card = _
  rw [padded_neighbors, Finset.card_union_of_disjoint (neighbors_disjoint G x c)]
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  rfl

/-- Internal degree compensation, from the original at-most-two bound. -/
theorem padded_degree_two (hdeg : ∀ x, G.degree x ≤ 2) (a : X × Fin 4) :
    (padded G).degree a = 2 := by
  rcases a with ⟨x, c⟩
  rw [padded_degree_sum, ports_degree _ (hdeg x)]
  have h := hdeg x
  omega

/-- The explicit color flips with copy parity. -/
def paddedColor (base : X → Bool) (a : X × Fin 4) : Bool := Bool.xor (base a.1) (copyParity a.2)

omit [DecidableEq X] in
theorem padded_color (base : X → Bool)
    (hbase : ∀ ⦃x y⦄, G.Adj x y → base x ≠ base y)
    (a b : X × Fin 4) (h : (padded G).Adj a b) :
    paddedColor base a ≠ paddedColor base b := by
  rcases a with ⟨x, c⟩
  rcases b with ⟨y, d⟩
  rcases h with ⟨rfl, hg⟩ | ⟨rfl, hp⟩
  · have hb := hbase hg
    cases hx : base x <;> cases hy : base y <;> cases hc : copyParity c <;>
      simp_all [paddedColor]
  · have hc := ports_color (G.degree x) c d hp
    cases hx : base x <;> cases hcp : copyParity c <;> cases hdp : copyParity d <;>
      simp_all [paddedColor]

omit [DecidableEq X] in
/-- Standard bipartition from the literal padded Bool color. -/
theorem padded_bipartite (base : X → Bool)
    (hbase : ∀ ⦃x y⦄, G.Adj x y → base x ≠ base y) :
    (padded G).IsBipartiteWith
      {a | paddedColor base a = false} {a | paddedColor base a = true} := by
  constructor
  · apply Set.disjoint_left.mpr
    intro a ha hb
    have he : (false : Bool) = true := ha.symm.trans hb
    cases he
  · intro a b hab
    have hn := padded_color G base hbase a b hab
    cases ha : paddedColor base a <;> cases hb : paddedColor base b <;> simp_all

/-- The pinned finite-cycle API applies to the actual padded graph. -/
theorem padded_isCycles (hdeg : ∀ x, G.degree x ≤ 2) : (padded G).IsCycles := by
  intro a _
  change Nat.card ((padded G).neighborSet a) = 2
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact padded_degree_two G hdeg a

/-- Every component has a genuine cycle with exactly its full vertex support. -/
theorem padded_component_cycle (hdeg : ∀ x, G.degree x ≤ 2)
    (c : (padded G).ConnectedComponent) (a : X × Fin 4) (ha : a ∈ c.supp) :
    ∃ p : (padded G).Walk a a, p.IsCycle ∧ p.toSubgraph.verts = c.supp := by
  have hd : 0 < (padded G).degree a := by rw [padded_degree_two G hdeg]; decide
  obtain ⟨b, hb⟩ := (SimpleGraph.degree_pos_iff_exists_adj (padded G) a).mp hd
  exact (padded_isCycles G hdeg).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha ⟨b, hb⟩

end Graph

section Matching
variable {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)
variable (M N : Finset (Fin m))

/-- Literal tag coloring of the actual two matchings. -/
def matchingColor : ({e // e ∈ M} ⊕ {f // f ∈ N}) → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

omit [DecidableEq V] in
theorem matching_color {a b : {e // e ∈ M} ⊕ {f // f ∈ N}}
    (h : (MatchingConflictGraph.graph src dst M N).Adj a b) :
    matchingColor M N a ≠ matchingColor M N b := by
  cases a <;> cases b
  · exact h.elim
  · simp [matchingColor]
  · simp [matchingColor]
  · exact h.elim

/-- Actual matching-input degree-two result: no external degree certificate. -/
theorem matching_padding_degree (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (a : ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4) :
    (padded (MatchingConflictGraph.graph src dst M N)).degree a = 2 :=
  padded_degree_two _ (degree_le_two src dst M N hM hN) a

/-- The actual padded matching graph has the explicit proved bipartition. -/
theorem matching_padding_color
    (a b : ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4)
    (h : (padded (MatchingConflictGraph.graph src dst M N)).Adj a b) :
    paddedColor (matchingColor M N) a ≠ paddedColor (matchingColor M N) b :=
  padded_color _ _ (fun {_ _} h => matching_color src dst M N h) a b h

/-- Standard bipartition on the actual padded matching graph. -/
theorem matching_padding_bipartite :
    (padded (MatchingConflictGraph.graph src dst M N)).IsBipartiteWith
      {a | paddedColor (matchingColor M N) a = false}
      {a | paddedColor (matchingColor M N) a = true} :=
  padded_bipartite _ _ (fun {_ _} h => matching_color src dst M N h)

/-- The existing full-component cycle theorem instantiated from actual
matching independence, without padded-degree or IsCycles hypotheses. -/
theorem matching_component_cycle (hM : IndependentEdges src dst M) (hN : IndependentEdges src dst N)
    (c : (padded (MatchingConflictGraph.graph src dst M N)).ConnectedComponent)
    (a : ({e // e ∈ M} ⊕ {f // f ∈ N}) × Fin 4) (ha : a ∈ c.supp) :
    ∃ p : (padded (MatchingConflictGraph.graph src dst M N)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp :=
  padded_component_cycle _ (degree_le_two src dst M N hM hN) c a ha

/-- The actual computed local solver supplies its own matching legality.
Only a legal comparison index and a component membership are inputs. -/
theorem solver_component_cycle (w : Fin m → ℕ) (k : ℕ) (j : GraphMatchingIndex src dst)
    (c : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).ConnectedComponent)
    (a : ({e // e ∈ solve src dst w k} ⊕ {f // f ∈ j.val}) × Fin 4) (ha : a ∈ c.supp) :
    ∃ p : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp :=
  matching_component_cycle src dst (solve src dst w k) j.val
    (solve_correct src dst w k).1 j.property c a ha

end Matching
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RegularizedConflictCycles

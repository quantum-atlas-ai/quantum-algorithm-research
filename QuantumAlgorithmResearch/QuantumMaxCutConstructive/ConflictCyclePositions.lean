import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RegularizedConflictCycles
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
set_option backward.isDefEq.respectTransparency false
/-!
# Two-color positions on the actual regularized conflict cycles

The cycle's proper Bool coloring proves even length. Its even and odd
positions inject into vertices and exhaust the two relative color classes
exactly once. These are proof-side cycle coordinates; no weighted copy-zero
window projection or global matching approximation is asserted here.
-/

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open IndependentMatchingBridge GeneralGraphStateRounding BoundedMatchingSearch MatchingConflictGraph
open RegularizedConflictCycles

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictCyclePositions

section Positions
variable {X : Type*} {G : SimpleGraph X} {a : X}

/-- A proper Bool color forces every closed walk to have even length. -/
theorem closed_even (col : G.Coloring Bool) (p : G.Walk a a) : Even p.length :=
  (col.even_length_iff_congr p).mpr Iff.rfl

/-- Prefix color equality identifies even indices, including both endpoints. -/
theorem color_getVert_iff_even (col : G.Coloring Bool) {b : X} (p : G.Walk a b)
    (i : ℕ) (hi : i ≤ p.length) : col (p.getVert i) = col a ↔ Even i := by
  have h := col.even_length_iff_congr (p.take i)
  rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hi] at h
  constructor
  · intro he
    exact h.mpr (Bool.eq_iff_iff.mp he.symm)
  · intro he
    exact (Bool.eq_iff_iff.mpr (h.mp he)).symm

def half (p : G.Walk a a) : ℕ := p.length / 2

def evenVertex (p : G.Walk a a) (i : Fin (half p)) : X := p.getVert (2 * i.val)
def oddVertex (p : G.Walk a a) (i : Fin (half p)) : X := p.getVert (2 * i.val + 1)

theorem length_eq_two_half (col : G.Coloring Bool) (p : G.Walk a a) :
    p.length = 2 * half p := by
  obtain ⟨n, hn⟩ := closed_even col p
  dsimp [half]
  omega

theorem half_ge_two (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle) :
    2 ≤ half p := by
  have hlen := length_eq_two_half col p
  have hmin := hp.three_le_length
  omega

theorem evenVertex_injective (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle) :
    Function.Injective (evenVertex p) := by
  intro i j h
  have hlen := length_eq_two_half col p
  have hi := i.isLt
  have hj := j.isLt
  have he := hp.getVert_injOn' (x₁ := 2 * i.val) (x₂ := 2 * j.val)
    (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) h
  apply Fin.ext
  omega

theorem oddVertex_injective (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle) :
    Function.Injective (oddVertex p) := by
  intro i j h
  have hlen := length_eq_two_half col p
  have hi := i.isLt
  have hj := j.isLt
  have he := hp.getVert_injOn' (x₁ := 2 * i.val + 1) (x₂ := 2 * j.val + 1)
    (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) h
  apply Fin.ext
  omega

theorem evenVertex_color (col : G.Coloring Bool) (p : G.Walk a a) (i : Fin (half p)) :
    col (evenVertex p i) = col a := by
  apply (color_getVert_iff_even col p (2 * i.val) ?_).mpr
  · exact ⟨i.val, by omega⟩
  · have hlen := length_eq_two_half col p
    have hi := i.isLt
    omega

theorem oddVertex_color (col : G.Coloring Bool) (p : G.Walk a a) (i : Fin (half p)) :
    col (oddVertex p i) ≠ col a := by
  intro h
  have hlen := length_eq_two_half col p
  have hi := i.isLt
  have he := (color_getVert_iff_even col p (2 * i.val + 1) (by omega)).mp h
  obtain ⟨n, hn⟩ := he
  omega

/-- Choose a position strictly before the repeated closing endpoint. -/
theorem cycle_vertex_position (p : G.Walk a a) (hp : p.IsCycle) (v : X) (hv : v ∈ p.support) :
    ∃ n, n < p.length ∧ p.getVert n = v := by
  obtain ⟨n, hn, hnle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  by_cases hlt : n < p.length
  · exact ⟨n, hlt, hn⟩
  · have he : n = p.length := by omega
    have hpos := hp.three_le_length
    refine ⟨0, by omega, ?_⟩
    simpa only [he, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using hn

/-- Each support vertex of the anchor color has exactly one even position. -/
theorem even_position_iff (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle) (v : X) :
    (v ∈ p.support ∧ col v = col a) ↔ ∃! i : Fin (half p), evenVertex p i = v := by
  constructor
  · rintro ⟨hv, hc⟩
    obtain ⟨n, hn, hnv⟩ := cycle_vertex_position p hp v hv
    have he : Even n := (color_getVert_iff_even col p n hn.le).mp (by rw [hnv]; exact hc)
    obtain ⟨r, hr⟩ := he
    have hlen := length_eq_two_half col p
    have hri : r < half p := by omega
    have hidx : 2 * r = n := by omega
    refine ⟨⟨r, hri⟩, ?_, ?_⟩
    · simpa only [evenVertex, hidx] using hnv
    · intro j hj
      apply evenVertex_injective col p hp
      exact hj.trans (by simpa only [evenVertex, hidx] using hnv.symm)
  · rintro ⟨i, hi, _⟩
    refine ⟨?_, ?_⟩
    · rw [← hi]
      exact p.getVert_mem_support _
    · rw [← hi]
      exact evenVertex_color col p i

/-- Each support vertex opposite the anchor color has one odd position. -/
theorem odd_position_iff (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle) (v : X) :
    (v ∈ p.support ∧ col v ≠ col a) ↔ ∃! i : Fin (half p), oddVertex p i = v := by
  constructor
  · rintro ⟨hv, hc⟩
    obtain ⟨n, hn, hnv⟩ := cycle_vertex_position p hp v hv
    have hne : ¬ Even n := by
      intro he
      exact hc (by rw [← hnv]; exact (color_getVert_iff_even col p n hn.le).mpr he)
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hne
    have hlen := length_eq_two_half col p
    have hri : r < half p := by omega
    have hidx : 2 * r + 1 = n := by omega
    refine ⟨⟨r, hri⟩, ?_, ?_⟩
    · simpa only [oddVertex, hidx] using hnv
    · intro j hj
      apply oddVertex_injective col p hp
      exact hj.trans (by simpa only [oddVertex, hidx] using hnv.symm)
  · rintro ⟨i, hi, _⟩
    refine ⟨?_, ?_⟩
    · rw [← hi]
      exact p.getVert_mem_support _
    · rw [← hi]
      exact oddVertex_color col p i

/-- Finite cyclic successor, also defined without a NeZero typeclass. -/
def nextIndex {t : ℕ} (i : Fin t) : Fin t :=
  if h : i.val + 1 < t then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

theorem nextIndex_ne {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : nextIndex i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  dsimp [nextIndex] at he
  have hi := i.isLt
  split_ifs at he <;> dsimp only at he <;> omega

/-- Same cyclic successor as the Fin group used by the certified window
counts, once its derived positive-size instance is installed. -/
theorem nextIndex_eq_add_one {t : ℕ} [NeZero t] (i : Fin t) : nextIndex i = i + 1 := by
  apply Fin.ext
  by_cases h : i.val + 1 < t
  · simp only [nextIndex, dif_pos h, Fin.val_mk, Fin.val_add]
    change i.val + 1 = (i.val + (1 % t)) % t
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  · simp only [nextIndex, dif_neg h, Fin.val_mk, Fin.val_add]
    change 0 = (i.val + (1 % t)) % t
    have hi := i.isLt
    have he : i.val + 1 = t := by omega
    rw [Nat.add_mod_mod, he, Nat.mod_self]

theorem even_odd_adj (col : G.Coloring Bool) (p : G.Walk a a) (i : Fin (half p)) :
    G.Adj (evenVertex p i) (oddVertex p i) := by
  have hlen := length_eq_two_half col p
  have hi := i.isLt
  exact p.adj_getVert_succ (by omega : 2 * i.val < p.length)

theorem odd_next_even_adj (col : G.Coloring Bool) (p : G.Walk a a) (i : Fin (half p)) :
    G.Adj (oddVertex p i) (evenVertex p (nextIndex i)) := by
  have hlen := length_eq_two_half col p
  have hi := i.isLt
  have ha := p.adj_getVert_succ (by omega : 2 * i.val + 1 < p.length)
  by_cases h : i.val + 1 < half p
  · have he : (nextIndex i).val = i.val + 1 := by simp [nextIndex, h]
    have hindex : 2 * (nextIndex i).val = 2 * i.val + 1 + 1 := by
      rw [he]
      omega
    simpa only [evenVertex, oddVertex, hindex] using ha
  · have he : (nextIndex i).val = 0 := by simp [nextIndex, h]
    have hend : 2 * i.val + 1 + 1 = p.length := by omega
    simpa only [evenVertex, oddVertex, he, mul_zero, hend,
      SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using ha

section Neighbors
variable [Fintype X] [DecidableEq X] [DecidableRel G.Adj]

/-- On an at-most-two-degree graph, these two distinct cycle neighbors are
all neighbors of the odd position, including the cyclic closing edge. -/
theorem odd_neighbors (col : G.Coloring Bool) (p : G.Walk a a) (hp : p.IsCycle)
    (i : Fin (half p)) (hdeg : G.degree (oddVertex p i) ≤ 2) (v : X) :
    G.Adj (oddVertex p i) v ↔ v = evenVertex p i ∨ v = evenVertex p (nextIndex i) := by
  have hleft := (even_odd_adj col p i).symm
  have hright := odd_next_even_adj col p i
  have hne : evenVertex p i ≠ evenVertex p (nextIndex i) := by
    intro h
    exact nextIndex_ne (half_ge_two col p hp) i ((evenVertex_injective col p hp) h.symm)
  constructor
  · intro hv
    by_cases h1 : v = evenVertex p i
    · exact Or.inl h1
    · by_cases h2 : v = evenVertex p (nextIndex i)
      · exact Or.inr h2
      · have hs : insert v ({evenVertex p i, evenVertex p (nextIndex i)} : Finset X) ⊆
            G.neighborFinset (oddVertex p i) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hv
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hleft
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hright
        have hc := Finset.card_le_card hs
        have hcard : (insert v ({evenVertex p i, evenVertex p (nextIndex i)} : Finset X)).card = 3 := by
          simp [h1, h2, hne]
        rw [hcard] at hc
        change (G.neighborFinset (oddVertex p i)).card ≤ 2 at hdeg
        omega
  · rintro (rfl | rfl)
    · exact hleft
    · exact hright

end Neighbors

end Positions
section Matching
variable {m : ℕ} {V : Type*} [DecidableEq V] (src dst : Fin m → V)

/-- Proper color constructed from the actual matching tags and copy parity. -/
def matchingColoring (M N : Finset (Fin m)) :
    (padded (MatchingConflictGraph.graph src dst M N)).Coloring Bool :=
  SimpleGraph.Coloring.mk (paddedColor (matchingColor M N))
    (fun {_ _} h => matching_padding_color src dst M N _ _ h)

/-- Real comparison and old vertices in copy zero have their intended colors. -/
theorem real_comparison_color (M N : Finset (Fin m)) (f : {f // f ∈ N}) :
    matchingColoring src dst M N (Sum.inr f, 0) = true := rfl

theorem real_old_color (M N : Finset (Fin m)) (e : {e // e ∈ M}) :
    matchingColoring src dst M N (Sum.inl e, 0) = false := rfl

/-- Full positional consumer for an actual computed solver component.
Neither parity, degree, coordinate injection, nor a cycle is input data. -/
theorem solver_component_positions (w : Fin m → ℕ) (k : ℕ) (j : GraphMatchingIndex src dst)
    (c : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).ConnectedComponent)
    (a : ({e // e ∈ solve src dst w k} ⊕ {f // f ∈ j.val}) × Fin 4) (ha : a ∈ c.supp) :
    let col := matchingColoring src dst (solve src dst w k) j.val
    ∃ p : (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Walk a a,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp ∧ Even p.length ∧
      p.length = 2 * half p ∧ 2 ≤ half p ∧
      (∀ v, (v ∈ c.supp ∧ col v = col a) ↔ ∃! i : Fin (half p), evenVertex p i = v) ∧
      (∀ v, (v ∈ c.supp ∧ col v ≠ col a) ↔ ∃! i : Fin (half p), oddVertex p i = v) ∧
      (∀ i : Fin (half p), ∀ v,
        (padded (MatchingConflictGraph.graph src dst (solve src dst w k) j.val)).Adj (oddVertex p i) v ↔
          v = evenVertex p i ∨ v = evenVertex p (nextIndex i)) := by
  intro col
  obtain ⟨p, hp, hverts⟩ := solver_component_cycle src dst w k j c a ha
  refine ⟨p, hp, hverts, closed_even col p, length_eq_two_half col p, half_ge_two col p hp, ?_, ?_, ?_⟩
  · intro v
    simpa only [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph] using even_position_iff col p hp v
  · intro v
    simpa only [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph] using odd_position_iff col p hp v
  · intro i v
    apply odd_neighbors col p hp i
    exact (matching_padding_degree src dst (solve src dst w k) j.val
      (solve_correct src dst w k).1 j.property _).le

end Matching

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConflictCyclePositions

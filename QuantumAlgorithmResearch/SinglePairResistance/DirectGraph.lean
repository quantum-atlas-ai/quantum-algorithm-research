module

public import QuantumAlgorithmResearch.SinglePairResistance.TreeSpectrum
public import QuantumAlgorithmResearch.SinglePairResistance.WordQuery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Explicit matching topology, its adjacency words and the query lower-bound interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.Direct

/-- The zero-based heap index of an internal vertex or a leaf. -/
def heap {m : ℕ} (u : Node m) : ℕ := (finSumFinEquiv u).val

/-- The two possible children of one internal heap vertex. -/
def parentOf {m : ℕ} (u v : Node m) : Prop :=
  heap u < m ∧ (heap v = 2 * heap u + 1 ∨ heap v = 2 * heap u + 2)

/-- Unit tree edges and the two copies of the unit leaf graph. -/
def fixedEdge {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) : Prop :=
  u.1 = v.1 ∧ (parentOf u.2 v.2 ∨ parentOf v.2 u.2 ∨
    match u.2, v.2 with
    | .inr i, .inr j => G.adjacent i j = true
    | _, _ => False)

/-- A cross-tree edge exists precisely for two copies of the same leaf. -/
def matchingBit {m : ℕ} (u v : Vertex m) : Option (Fin (m+1)) :=
  match u.2, v.2 with
  | .inr i, .inr j => if u.1 ≠ v.1 ∧ i = j then some i else none
  | _, _ => none

/-- The full topology is the fixed unit-edge graph together with the matching. -/
def adjacent {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) : Prop :=
  fixedEdge G u v ∨ (matchingBit u v).isSome = true

/-- The tree and leaf part of adjacency is undirected. -/
theorem fixedEdge_symm {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) :
    fixedEdge G u v ↔ fixedEdge G v u := by
  obtain ⟨s, u⟩ := u
  obtain ⟨t, v⟩ := v
  unfold fixedEdge
  refine and_congr eq_comm ?_
  rw [or_left_comm]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  cases u <;> cases v <;> try rfl
  rename_i i j
  change G.adjacent i j = true ↔ G.adjacent j i = true
  rw [G.symmetric i j]

/-- Neither tree edges nor simple leaf edges have self-loops. -/
theorem fixedEdge_irrefl {m : ℕ} (G : LeafGraph (m+1)) (u : Vertex m) : ¬ fixedEdge G u u := by
  have h : ¬ parentOf u.2 u.2 := by
    intro h
    rcases h.2 with h | h <;> omega
  obtain ⟨s, u⟩ := u
  cases u <;> simp [fixedEdge, h, G.loopless]

/-- Both directed views of one matching edge name the same bit. -/
theorem matchingBit_symm {m : ℕ} (u v : Vertex m) : matchingBit u v = matchingBit v u := by
  obtain ⟨s, u⟩ := u
  obtain ⟨t, v⟩ := v
  cases u <;> cases v <;> simp only [matchingBit]
  rename_i i j
  by_cases h : s = t
  · simp [h]
  · by_cases hij : i = j
    · subst j
      simp [h, Ne.symm h]
    · simp [hij, Ne.symm hij]

/-- No matching edge is a loop. -/
theorem matchingBit_self {m : ℕ} (u : Vertex m) : matchingBit u u = none := by
  obtain ⟨s, u⟩ := u
  cases u <;> simp [matchingBit]

/-- Symmetric adjacency gives the same graph in both directions. -/
theorem adjacent_symm {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) :
    adjacent G u v ↔ adjacent G v u := by
  unfold adjacent
  rw [fixedEdge_symm G u v, matchingBit_symm u v]

/-- The constructed undirected graph is loopless. -/
theorem adjacent_irrefl {m : ℕ} (G : LeafGraph (m+1)) (u : Vertex m) :
    ¬ adjacent G u u := by
  simp [adjacent, matchingBit_self, fixedEdge_irrefl]

/-- The whole weight matrix, with zero at nonedges. -/
def weight {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool) (u v : Vertex m) : ℝ :=
  match matchingBit u v with
  | some i => conductance (x i)
  | none => if fixedEdge G u v then 1 else 0

/-- A conductance is positive exactly at the neighboring vertices. -/
theorem weight_pos_iff {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Vertex m) : 0 < weight G x u v ↔ adjacent G u v := by
  cases h : matchingBit u v with
  | none => by_cases hf : fixedEdge G u v <;> simp [weight, adjacent, h, hf]
  | some i => cases hb : x i <;> simp [weight, adjacent, h, conductance, hb]

/-- The only weights are the nonedge zero and the conductance words one and two. -/
theorem weight_values {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Vertex m) : weight G x u v ∈ ({0, 1, 2} : Finset ℝ) := by
  cases h : matchingBit u v with
  | none => by_cases hf : fixedEdge G u v <;> simp [weight, h, hf]
  | some i => cases hb : x i <;> simp [weight, conductance, h, hb]

/-- Edge weights agree in both orientations. -/
theorem weight_symm {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Vertex m) : weight G x u v = weight G x v u := by
  unfold weight
  rw [matchingBit_symm u v, fixedEdge_symm G u v]

/-- Fixed neighbor enumeration, shared by all hidden bit strings. -/
noncomputable def neighbors {m : ℕ} (G : LeafGraph (m+1)) (u : Vertex m) : List (Vertex m) :=
  (Finset.univ.filter (adjacent G u)).toList

/-- Every graph edge is present in the fixed neighbor enumeration. -/
theorem mem_neighbors {m : ℕ} (G : LeafGraph (m+1)) (u v : Vertex m) :
    v ∈ neighbors G u ↔ adjacent G u v := by
  simp [neighbors]

/-- There are no repeated ports in a neighbor row. -/
theorem neighbors_nodup {m : ℕ} (G : LeafGraph (m+1)) (u : Vertex m) :
    (neighbors G u).Nodup := by
  exact Finset.nodup_toList _

/-- A degree query or one of the twelve port queries at a given vertex. -/
abbrev Address (m : ℕ) := Vertex m × Option (Fin 12)

/-- A leaf matching bit owns any port that names its edge; degrees and absent ports are fixed. -/
noncomputable def owner {m : ℕ} (G : LeafGraph (m+1)) (a : Address m) : Option (Fin (m+1)) :=
  match a.2 with
  | none => none
  | some k => ((neighbors G a.1)[k.val]?).bind (matchingBit a.1)

/-- Adjacency table replies. In a neighbor reply the Boolean encodes conductance 1 or 2. -/
inductive Reply (V : Type*)
  | degree (degree : ℕ)
  | empty
  | edge (vertex : V) (high : Bool)

/-- The literal graph answer at a degree or port address. -/
noncomputable def answer {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (a : Address m) : Reply (Vertex m) :=
  match a.2 with
  | none => .degree (neighbors G a.1).length
  | some k =>
    match (neighbors G a.1)[k.val]? with
    | none => .empty
    | some v => .edge v ((matchingBit a.1 v).elim false x)

/-- For a fixed address, a single selected Boolean is sufficient to compute its literal answer. -/
noncomputable def localAnswer {m : ℕ} (G : LeafGraph (m+1)) (a : Address m)
    (b : Bool) : Reply (Vertex m) :=
  match a.2 with
  | none => .degree (neighbors G a.1).length
  | some k =>
    match (neighbors G a.1)[k.val]? with
    | none => .empty
    | some v => .edge v ((matchingBit a.1 v).elim false (fun _ => b))

/-- The word's fixed data and one controlling bit give the true neighbor and conductance reply. -/
theorem localAnswer_eq {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (a : Address m) : localAnswer G a ((owner G a).elim false x) = answer G x a := by
  obtain ⟨u, slot⟩ := a
  cases slot with
  | none => rfl
  | some k =>
    cases h : (neighbors G u)[k.val]? with
    | none => simp [localAnswer, answer, h]
    | some v =>
      cases i : matchingBit u v <;> simp [localAnswer, answer, owner, h, i]

/-- XOR loading is its own inverse, with arbitrary untouched workspace. -/
def xorPerm {w : ℕ} {Work : Type*} (word : BitVec w) : Equiv.Perm (BitVec w × Work) where
  toFun b := (b.1 ^^^ word, b.2)
  invFun b := (b.1 ^^^ word, b.2)
  left_inv b := Prod.ext (by simp [BitVec.xor_assoc]) rfl
  right_inv b := Prod.ext (by simp [BitVec.xor_assoc]) rfl

/-- The reversible graph oracle XORs the encoded adjacency reply to the target word. -/
noncomputable def wordOracle {m w : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*) :
    Query.WordOracle (m+1) (Address m) (BitVec w × Work) where
  owner := owner G
  perm a b := xorPerm (encode (localAnswer G a b))

/-- On amplitudes the actual graph oracle is exactly XOR of its literal graph answer. -/
theorem wordOracle_act {m w : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*)
    (x : Fin (m+1) → Bool) (ψ : Query.State (Address m) (BitVec w × Work))
    (a : Address m) (b : BitVec w × Work) :
    (wordOracle G encode Work).act x ψ a b = ψ a (b.1 ^^^ encode (answer G x a), b.2) := by
  change ψ a (b.1 ^^^ encode (localAnswer G a ((owner G a).elim false x)), b.2) = _
  rw [localAnswer_eq]

/-- The finite list of all permitted degree and port addresses. -/
noncomputable def readAll {m : ℕ} : List (Address m) := Finset.univ.toList

/-- Reading every degree and port address uses thirteen words per vertex. -/
theorem readAll_length (m : ℕ) : (@readAll m).length = 13 * (4 * (m+1) - 2) := by
  unfold readAll
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, card_vertex]
  simp [mul_comm]

/-- A full scan visits every word, including degree and out-of-range port responses. -/
theorem mem_readAll {m : ℕ} (a : Address m) : a ∈ readAll := by simp [readAll]

/-- When all rows fit in twelve slots, every actual neighbor is returned by a scanned query. -/
theorem readAll_edge {m : ℕ} (G : LeafGraph (m+1)) (x : Fin (m+1) → Bool)
    (u v : Vertex m) (cap : (neighbors G u).length ≤ 12) (h : adjacent G u v) :
    ∃ a ∈ readAll, a.1 = u ∧ answer G x a = Reply.edge v ((matchingBit u v).elim false x) := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ((mem_neighbors G u v).2 h)
  have hlen := (List.getElem?_eq_some_iff.mp hk).choose
  let a : Address m := (u, some ⟨k, hlen.trans_le cap⟩)
  exact ⟨a, mem_readAll a, rfl, by simp [a, answer, hk]⟩

/-- A complete table scan determines all weights in a bounded-degree instance of the direct
family, including the hidden matching weights. -/
theorem readAll_determines_weights {m : ℕ} (G : LeafGraph (m+1))
    (x y : Fin (m+1) → Bool) (cap : ∀ u, (neighbors G u).length ≤ 12)
    (same : ∀ a ∈ readAll, answer G x a = answer G y a) (u v : Vertex m) :
    weight G x u v = weight G y u v := by
  cases bit : matchingBit u v with
  | none => simp [weight, bit]
  | some i =>
    have edge : adjacent G u v := Or.inr (by simp [bit])
    obtain ⟨a, scanned, au, ax⟩ := readAll_edge G x u v (cap u) edge
    obtain ⟨vertex, slot⟩ := a
    change vertex = u at au
    subst vertex
    cases slot with
    | none => simp [answer] at ax
    | some k =>
      cases h : (neighbors G u)[k.val]? with
      | none => simp [answer, h] at ax
      | some j =>
        simp only [answer, h, Reply.edge.injEq] at ax
        have named : j = v := ax.1
        subst j
        have eq : x i = y i := by simpa [answer, h, bit] using same (u, some k) scanned
        simp [weight, bit, eq]

/-- A matching current of at least 5/(6q) yields the explicit resistance flip gap. -/
theorem gap_of_large_current {q : ℕ} (hq : 0 < q) {j R S : ℝ}
    (large : (5/6 : ℝ) / (q : ℝ) ≤ j) (rankOne : j ^ 2 / 4 ≤ |R - S|) :
    25 / (144 * (q : ℝ) ^ 2) ≤ |R - S| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj := pow_le_pow_left₀
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) hq'.le) large 2
  calc
    _ = (((5 / 6 : ℝ) / (q : ℝ)) ^ 2) / 4 := by
      field_simp
      ring
    _ ≤ j ^ 2 / 4 := div_le_div_of_nonneg_right hj (by norm_num)
    _ ≤ _ := rankOne

/-- On the explicit adjacency-word oracle, the separation established from current
data forces a linear number of word queries at the main precision. -/
theorem query_lower_of_currents {m w T : ℕ} (G : LeafGraph (m+1))
    (encode : Reply (Vertex m) → BitVec w) (Work : Type*) [Fintype (BitVec w)] [Fintype Work]
    (P : Query.Program (Address m) (BitVec w × Work) T)
    (hq : 4 ≤ m+1) (R : (Fin (m+1) → Bool) → ℝ)
    (j : (Fin (m+1) → Bool) → Fin (m+1) → ℝ)
    (total : ∀ x, ∑ i, j x i = 1)
    (energyBound : ∀ x, ∑ i, j x i ^ 2 ≤ 2 / ((m+1 : ℕ) : ℝ))
    (resistanceBound : ∀ x, R x < 2)
    (flipBound : ∀ x i, j x i ^ 2 / 4 ≤ |R x - R (Query.flip x i)|)
    (success : ∀ x, 2 / 3 ≤ Query.probability P.outcome
      (Acceptable (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (R x))
      (P.run (wordOracle G encode Work) x T)) :
    (4 * ((m+1 : ℕ) : ℝ) - 2) / 10368 ≤ (T : ℝ) := by
  have h := Query.query_lower_bound P (wordOracle G encode Work) R
    (1 / (2 * (4 * ((m+1 : ℕ) : ℝ) - 2) ^ 2)) (((m+1 : ℕ) : ℝ) / 72)
    (fun x => directWitness_card hq (j x) (R x) (fun i => R (Query.flip x i))
      (total x) (energyBound x) (resistanceBound x) (fun _ => resistanceBound _) (flipBound x))
    success
  linarith

end QuantumAlgorithmResearch.SinglePairResistance.Direct

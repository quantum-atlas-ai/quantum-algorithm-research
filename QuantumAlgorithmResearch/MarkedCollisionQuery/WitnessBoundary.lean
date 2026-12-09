module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.FinCases
public import Qatlib.Concepts.GraphQuery.EdgeQuery.GraphCollision

/-!

# OR-marked edges and station 5-cycles

Proposition 6.2 of arXiv:2605.09017v2 reduces `GC_G ∘ OR_n` to a 5-cycle
through a fixed station. The pinned interface
`Qatlib.Concepts.GraphQuery.GcBaselines.cycleGadgetEquivalence` only exports
the Boolean identity `cycle5ThroughStation (gadgetAdjAt adj x) = gcOr adj x`,
by a 256-way layer case split that does not return a witness.
`gadgetOracleQuerySimulation` and `cycleAlgorithmLabelReduction` then transport
that Boolean answer across a clean compilation with query count `2Q` and gate
count `G + 3Q`. They do not state the composition with `graphCollision`, and
they do not classify cycle orientations.

This module supplies the missing combinatorial boundary:

* `rowOr` is the per-vertex OR, and `gcOr_eq_graphCollision_rowOr` identifies
  `gcOr` with `graphCollision` of those row-wise ORs;
* an OR-marked edge produces both the forward station cycle
  `station — layer 0 — layer 1 — layer 2 — layer 3 — station` and the reverse
  cycle, and the reverse middle edge is the same directed bit `adj u v`;
* every station 5-cycle on `gadgetAdjAt` is one of those two orientations;
* the `n = 2` certificate separates a directed marked edge, a one-endpoint OR,
  two bits on a single vertex, and a fully marked non-edge.

The query bound `Ω(√n · Q(GC_n))`, the composition factor `Θ(√n)`, and the
worst-case gap between `Ω(√n)` and `O(n^{2/3})` are not claimed.

`GadgetVertex`, `gadgetAdjAt`, `gcOr`, and `cycle5ThroughStation` are the
combinatorial fragment of `Section6Gadget`, copied here so this module does
not import the query-circuit stack. They are not yet proved equal to those
pinned constants.
-/

namespace QuantumAlgorithmResearch.MarkedCollisionQuery

@[expose] public section

open Qatlib.Concepts.GraphQuery.EdgeQuery

set_option autoImplicit false

/-- Station plus four layers of `n` vertices, as in the Section 6 gadget. -/
public inductive GadgetVertex (n : ℕ) where
  | station : GadgetVertex n
  | layer : Fin 4 → Fin n → GadgetVertex n
  deriving DecidableEq

/-- `GC_G ∘ OR_n`: an edge whose two endpoint rows are each somewhere positive. -/
public def gcOr {n : ℕ} (adj x : Fin n → Fin n → Bool) : Bool :=
  decide (∃ u v : Fin n, adj u v = true ∧ (∃ a, x u a = true) ∧ (∃ a, x v a = true))

/-- Gadget adjacency: station touches layers 0 and 3, labels sit on the outer
bands, and `adj` is copied onto both orders of layers 1 and 2. -/
public def gadgetAdjAt {n : ℕ} (adj x : Fin n → Fin n → Bool) :
    GadgetVertex n → GadgetVertex n → Bool
  | .station, .layer 0 _ => true
  | .layer 0 _, .station => true
  | .station, .layer 3 _ => true
  | .layer 3 _, .station => true
  | .layer 1 j, .layer 2 k => adj j k
  | .layer 2 k, .layer 1 j => adj j k
  | .layer 0 a, .layer 1 b => x b a
  | .layer 1 b, .layer 0 a => x b a
  | .layer 2 b, .layer 3 a => x b a
  | .layer 3 a, .layer 2 b => x b a
  | _, _ => false

/-- Bijection with a unit summand plus four layers, used only to build `Fintype`. -/
public def gadgetVertexSumEquiv (n : ℕ) : GadgetVertex n ≃ (Unit ⊕ (Fin 4 × Fin n)) where
  toFun
    | .station => .inl ()
    | .layer ℓ j => .inr (ℓ, j)
  invFun
    | .inl _ => .station
    | .inr p => .layer p.1 p.2
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

/-- Finite enumeration of gadget vertices. -/
public instance gadgetVertexFintype (n : ℕ) : Fintype (GadgetVertex n) :=
  .ofEquiv (Unit ⊕ (Fin 4 × Fin n)) (gadgetVertexSumEquiv n).symm

/-- A simple 5-cycle through the station. -/
public def cycle5ThroughStation {n : ℕ} (A : GadgetVertex n → GadgetVertex n → Bool) : Bool :=
  decide (∃ v1 v2 v3 v4 : GadgetVertex n,
    v1 ≠ .station ∧ v2 ≠ .station ∧ v3 ≠ .station ∧ v4 ≠ .station ∧
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
      A .station v1 = true ∧ A v1 v2 = true ∧ A v2 v3 = true ∧ A v3 v4 = true ∧
      A v4 .station = true)

/-- A definitionally absent gadget edge cannot be required. -/
lemma no_edge {n : ℕ} {adj x : Fin n → Fin n → Bool} {p q : GadgetVertex n}
    (hfalse : gadgetAdjAt adj x p q = false) (h : gadgetAdjAt adj x p q = true) : False :=
  absurd (hfalse.symm.trans h) Bool.false_ne_true

/-- A layer vertex is not the station. -/
lemma layer_ne_station {n : ℕ} (ℓ : Fin 4) (j : Fin n) :
    GadgetVertex.layer ℓ j ≠ GadgetVertex.station := by
  intro h
  cases h

/-- Distinct layers give distinct gadget vertices. -/
lemma layer_ne_of_ne {n : ℕ} {ℓ k : Fin 4} {j i : Fin n} (hℓ : ℓ ≠ k) :
    GadgetVertex.layer ℓ j ≠ GadgetVertex.layer k i := by
  intro h
  exact hℓ (cast (GadgetVertex.layer.injEq ℓ j k i) h).1

/-- The per-vertex OR used by `GC_G ∘ OR_n`: row `u` is positive when some bit is set. -/
public def rowOr {n : ℕ} (x : Fin n → Fin n → Bool) (u : Fin n) : Bool :=
  decide (∃ a, x u a = true)

/-- An edge whose two endpoints are each positive under `rowOr`, with explicit bit indices. -/
public structure OrMarkedEdge (n : ℕ) (adj x : Fin n → Fin n → Bool) where
  u : Fin n
  v : Fin n
  bitU : Fin n
  bitV : Fin n
  edge : adj u v = true
  markU : x u bitU = true
  markV : x v bitV = true

/-- The two undirected orientations of a station 5-cycle on the four gadget layers. -/
public inductive GadgetCycleOrientation where
  | forward
  | reverse

/-- A simple 5-cycle through `station` in the sense of `cycle5ThroughStation`. -/
public structure StationCycle5 (n : ℕ) (A : GadgetVertex n → GadgetVertex n → Bool) where
  v1 : GadgetVertex n
  v2 : GadgetVertex n
  v3 : GadgetVertex n
  v4 : GadgetVertex n
  ne1 : v1 ≠ GadgetVertex.station
  ne2 : v2 ≠ GadgetVertex.station
  ne3 : v3 ≠ GadgetVertex.station
  ne4 : v4 ≠ GadgetVertex.station
  d12 : v1 ≠ v2
  d13 : v1 ≠ v3
  d14 : v1 ≠ v4
  d23 : v2 ≠ v3
  d24 : v2 ≠ v4
  d34 : v3 ≠ v4
  e0 : A GadgetVertex.station v1 = true
  e1 : A v1 v2 = true
  e2 : A v2 v3 = true
  e3 : A v3 v4 = true
  e4 : A v4 GadgetVertex.station = true

/-- Layer coordinates of the forward and reverse station cycles of an OR-marked edge. -/
public def OrMarkedEdge.vertices {n : ℕ} {adj x : Fin n → Fin n → Bool}
    (w : OrMarkedEdge n adj x) :
    GadgetCycleOrientation →
      GadgetVertex n × GadgetVertex n × GadgetVertex n × GadgetVertex n
  | .forward =>
      (.layer 0 w.bitU, .layer 1 w.u, .layer 2 w.v, .layer 3 w.bitV)
  | .reverse =>
      (.layer 3 w.bitV, .layer 2 w.v, .layer 1 w.u, .layer 0 w.bitU)

/-- `gcOr` is graph collision of the row-wise OR, i.e. the predicate `GC_G ∘ OR_n`. -/
public theorem gcOr_eq_graphCollision_rowOr {n : ℕ}
    (adj x : Fin n → Fin n → Bool) :
    gcOr adj x = graphCollision adj (rowOr x) := by
  have hiff :
      (∃ u v : Fin n, adj u v = true ∧ (∃ a, x u a = true) ∧ (∃ a, x v a = true)) ↔
      (∃ u v : Fin n, adj u v = true ∧ rowOr x u = true ∧ rowOr x v = true) := by
    constructor
    · rintro ⟨u, v, he, ha, hb⟩
      exact ⟨u, v, he, decide_eq_true ha, decide_eq_true hb⟩
    · rintro ⟨u, v, he, hu, hv⟩
      exact ⟨u, v, he, of_decide_eq_true hu, of_decide_eq_true hv⟩
  simp only [gcOr, graphCollision]
  by_cases hp :
      ∃ u v : Fin n, adj u v = true ∧ (∃ a, x u a = true) ∧ (∃ a, x v a = true)
  · simp [decide_eq_true hp, decide_eq_true (hiff.mp hp)]
  · simp [decide_eq_false hp, decide_eq_false (fun hq => hp (hiff.mpr hq))]

/-- A station neighbor lies in layer 0 or layer 3. -/
public lemma gadgetAdjAt_station_left_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {v : GadgetVertex n} (h : gadgetAdjAt adj x .station v = true) :
    (∃ i, v = .layer 0 i) ∨ (∃ i, v = .layer 3 i) := by
  cases v with
  | station => exact False.elim (no_edge rfl h)
  | layer ℓ j =>
    fin_cases ℓ
    · exact Or.inl ⟨j, rfl⟩
    · exact False.elim (no_edge rfl h)
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl⟩

/-- A vertex adjacent to the station lies in layer 0 or layer 3. -/
public lemma gadgetAdjAt_station_right_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {v : GadgetVertex n} (h : gadgetAdjAt adj x v .station = true) :
    (∃ i, v = .layer 0 i) ∨ (∃ i, v = .layer 3 i) := by
  cases v with
  | station => exact False.elim (no_edge rfl h)
  | layer ℓ j =>
    fin_cases ℓ
    · exact Or.inl ⟨j, rfl⟩
    · exact False.elim (no_edge rfl h)
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl⟩

/-- Neighbors of a layer-0 vertex are the station, or a layer-1 vertex selected by `x`. -/
public lemma gadgetAdjAt_layer0_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {a : Fin n} {w : GadgetVertex n} (h : gadgetAdjAt adj x (.layer 0 a) w = true) :
    w = .station ∨ ∃ b, w = .layer 1 b ∧ x b a = true := by
  cases w with
  | station => exact Or.inl rfl
  | layer ℓ j =>
    fin_cases ℓ
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl, h⟩
    · exact False.elim (no_edge rfl h)
    · exact False.elim (no_edge rfl h)

/-- Neighbors of a layer-1 vertex are a layer-0 label bit or a layer-2 `adj` bit. -/
public lemma gadgetAdjAt_layer1_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {b : Fin n} {w : GadgetVertex n} (h : gadgetAdjAt adj x (.layer 1 b) w = true) :
    (∃ a, w = .layer 0 a ∧ x b a = true) ∨ (∃ k, w = .layer 2 k ∧ adj b k = true) := by
  cases w with
  | station => exact False.elim (no_edge rfl h)
  | layer ℓ j =>
    fin_cases ℓ
    · exact Or.inl ⟨j, rfl, h⟩
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl, h⟩
    · exact False.elim (no_edge rfl h)

/-- Neighbors of a layer-2 vertex are a layer-1 `adj` bit or a layer-3 label bit.
The layer-1 bit is `adj j c`, the same directed value stored on `(layer 1, layer 2)`. -/
public lemma gadgetAdjAt_layer2_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {c : Fin n} {w : GadgetVertex n} (h : gadgetAdjAt adj x (.layer 2 c) w = true) :
    (∃ j, w = .layer 1 j ∧ adj j c = true) ∨ (∃ a, w = .layer 3 a ∧ x c a = true) := by
  cases w with
  | station => exact False.elim (no_edge rfl h)
  | layer ℓ j =>
    fin_cases ℓ
    · exact False.elim (no_edge rfl h)
    · exact Or.inl ⟨j, rfl, h⟩
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl, h⟩

/-- Neighbors of a layer-3 vertex are the station, or a layer-2 vertex selected by `x`. -/
public lemma gadgetAdjAt_layer3_true {n : ℕ} {adj x : Fin n → Fin n → Bool}
    {d : Fin n} {w : GadgetVertex n} (h : gadgetAdjAt adj x (.layer 3 d) w = true) :
    w = .station ∨ ∃ b, w = .layer 2 b ∧ x b d = true := by
  cases w with
  | station => exact Or.inl rfl
  | layer ℓ j =>
    fin_cases ℓ
    · exact False.elim (no_edge rfl h)
    · exact False.elim (no_edge rfl h)
    · exact Or.inr ⟨j, rfl, h⟩
    · exact False.elim (no_edge rfl h)

/-- The forward station cycle named in Proposition 6.2. -/
public def OrMarkedEdge.toForwardCycle {n : ℕ} {adj x : Fin n → Fin n → Bool}
    (w : OrMarkedEdge n adj x) : StationCycle5 n (gadgetAdjAt adj x) where
  v1 := .layer 0 w.bitU
  v2 := .layer 1 w.u
  v3 := .layer 2 w.v
  v4 := .layer 3 w.bitV
  ne1 := layer_ne_station 0 w.bitU
  ne2 := layer_ne_station 1 w.u
  ne3 := layer_ne_station 2 w.v
  ne4 := layer_ne_station 3 w.bitV
  d12 := layer_ne_of_ne (by decide : (0 : Fin 4) ≠ 1)
  d13 := layer_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
  d14 := layer_ne_of_ne (by decide : (0 : Fin 4) ≠ 3)
  d23 := layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
  d24 := layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 3)
  d34 := layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 3)
  e0 := rfl
  e1 := w.markU
  e2 := w.edge
  e3 := w.markV
  e4 := rfl

/-- The reverse station cycle. Its middle edge is `adj u v`, not `adj v u`. -/
public def OrMarkedEdge.toReverseCycle {n : ℕ} {adj x : Fin n → Fin n → Bool}
    (w : OrMarkedEdge n adj x) : StationCycle5 n (gadgetAdjAt adj x) where
  v1 := .layer 3 w.bitV
  v2 := .layer 2 w.v
  v3 := .layer 1 w.u
  v4 := .layer 0 w.bitU
  ne1 := layer_ne_station 3 w.bitV
  ne2 := layer_ne_station 2 w.v
  ne3 := layer_ne_station 1 w.u
  ne4 := layer_ne_station 0 w.bitU
  d12 := layer_ne_of_ne (by decide : (3 : Fin 4) ≠ 2)
  d13 := layer_ne_of_ne (by decide : (3 : Fin 4) ≠ 1)
  d14 := layer_ne_of_ne (by decide : (3 : Fin 4) ≠ 0)
  d23 := layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 1)
  d24 := layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 0)
  d34 := layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 0)
  e0 := rfl
  e1 := w.markV
  e2 := w.edge
  e3 := w.markU
  e4 := rfl

/-- Every station 5-cycle on the gadget is the forward or reverse orientation of an OR-marked edge. -/
public theorem stationCycle5_orMarkedEdge {n : ℕ} {adj x : Fin n → Fin n → Bool}
    (C : StationCycle5 n (gadgetAdjAt adj x)) :
    ∃ o : GadgetCycleOrientation, ∃ w : OrMarkedEdge n adj x,
      (C.v1, C.v2, C.v3, C.v4) = w.vertices o := by
  rcases gadgetAdjAt_station_left_true C.e0 with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h12 := gadgetAdjAt_layer0_true (hi ▸ C.e1)
    rcases h12 with hsta | ⟨u, hu, hxu⟩
    · exact absurd hsta C.ne2
    · rcases gadgetAdjAt_layer1_true (hu ▸ C.e2) with ⟨_a, ha, _⟩ | ⟨v, hv, he⟩
      · have h34 := gadgetAdjAt_layer0_true (ha ▸ C.e3)
        rcases h34 with hsta | ⟨b, hb, _⟩
        · exact absurd hsta C.ne4
        · rcases gadgetAdjAt_station_right_true C.e4 with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact absurd (hb.symm.trans ht) (layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 0))
          · exact absurd (hb.symm.trans ht) (layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 3))
      · rcases gadgetAdjAt_layer2_true (hv ▸ C.e3) with ⟨j, hj, _⟩ | ⟨d, hd, hxd⟩
        · rcases gadgetAdjAt_station_right_true C.e4 with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact absurd (hj.symm.trans ht) (layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 0))
          · exact absurd (hj.symm.trans ht) (layer_ne_of_ne (by decide : (1 : Fin 4) ≠ 3))
        · let w : OrMarkedEdge n adj x := ⟨u, v, i, d, he, hxu, hxd⟩
          refine ⟨.forward, w, ?_⟩
          rw [hi, hu, hv, hd]
          rfl
  · rcases gadgetAdjAt_layer3_true (hi ▸ C.e1) with hsta | ⟨v, hv, hxv⟩
    · exact absurd hsta C.ne2
    · rcases gadgetAdjAt_layer2_true (hv ▸ C.e2) with ⟨u, hu, he⟩ | ⟨a, ha, _⟩
      · rcases gadgetAdjAt_layer1_true (hu ▸ C.e3) with
          ⟨bitU, hbit, hxu⟩ | ⟨k, hk, _⟩
        · let w : OrMarkedEdge n adj x := ⟨u, v, bitU, i, he, hxu, hxv⟩
          refine ⟨.reverse, w, ?_⟩
          rw [hi, hv, hu, hbit]
          rfl
        · rcases gadgetAdjAt_station_right_true C.e4 with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact absurd (hk.symm.trans ht) (layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 0))
          · exact absurd (hk.symm.trans ht) (layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 3))
      · rcases gadgetAdjAt_layer3_true (ha ▸ C.e3) with hsta | ⟨b, hb, _⟩
        · exact absurd hsta C.ne4
        · rcases gadgetAdjAt_station_right_true C.e4 with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact absurd (hb.symm.trans ht) (layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 0))
          · exact absurd (hb.symm.trans ht) (layer_ne_of_ne (by decide : (2 : Fin 4) ≠ 3))

/-- A packaged station cycle is exactly a positive `cycle5ThroughStation` answer. -/
public theorem nonempty_stationCycle5_iff {n : ℕ}
    (A : GadgetVertex n → GadgetVertex n → Bool) :
    Nonempty (StationCycle5 n A) ↔ cycle5ThroughStation A = true := by
  constructor
  · rintro ⟨C⟩
    exact decide_eq_true ⟨C.v1, C.v2, C.v3, C.v4, C.ne1, C.ne2, C.ne3, C.ne4,
      C.d12, C.d13, C.d14, C.d23, C.d24, C.d34, C.e0, C.e1, C.e2, C.e3, C.e4⟩
  · intro h
    rcases of_decide_eq_true h with ⟨v1, v2, v3, v4, hv⟩
    rcases hv with ⟨ne1, ne2, ne3, ne4, d12, d13, d14, d23, d24, d34, e0, e1, e2, e3, e4⟩
    exact ⟨⟨v1, v2, v3, v4, ne1, ne2, ne3, ne4, d12, d13, d14, d23, d24, d34,
      e0, e1, e2, e3, e4⟩⟩

/-- An OR-marked edge is exactly a positive `gcOr` answer. -/
public theorem nonempty_orMarkedEdge_iff_gcOr {n : ℕ} (adj x : Fin n → Fin n → Bool) :
    Nonempty (OrMarkedEdge n adj x) ↔ gcOr adj x = true := by
  constructor
  · rintro ⟨w⟩
    exact decide_eq_true ⟨w.u, w.v, w.edge, ⟨w.bitU, w.markU⟩, ⟨w.bitV, w.markV⟩⟩
  · intro h
    rcases of_decide_eq_true h with ⟨u, v, he, ⟨a, ha⟩, ⟨d, hd⟩⟩
    exact ⟨⟨u, v, a, d, he, ha, hd⟩⟩

/-- On the Section 6 gadget, station 5-cycles and `GC_G ∘ OR_n` are the same Boolean. -/
public theorem gcOr_eq_cycle5ThroughStation_gadget {n : ℕ}
    (adj x : Fin n → Fin n → Bool) :
    gcOr adj x = cycle5ThroughStation (gadgetAdjAt adj x) := by
  cases hgc : gcOr adj x <;> cases hcy : cycle5ThroughStation (gadgetAdjAt adj x)
  · rfl
  · obtain ⟨C⟩ := (nonempty_stationCycle5_iff _).2 hcy
    obtain ⟨_, w, _⟩ := stationCycle5_orMarkedEdge C
    have hpos : gcOr adj x = true := (nonempty_orMarkedEdge_iff_gcOr adj x).1 ⟨w⟩
    exact absurd (hgc.symm.trans hpos) Bool.false_ne_true
  · obtain ⟨w⟩ := (nonempty_orMarkedEdge_iff_gcOr adj x).2 hgc
    have hpos : cycle5ThroughStation (gadgetAdjAt adj x) = true :=
      (nonempty_stationCycle5_iff _).1 ⟨w.toForwardCycle⟩
    exact absurd (hcy.symm.trans hpos) Bool.false_ne_true
  · rfl

/-! ### Finite certificate, `n = 2`

The adjacency bit `0 → 1` is present and `1 → 0` is absent. Both endpoint rows
have one true bit. The reverse 5-cycle is nevertheless present, and its middle
edge is `adj 0 1`.
-/

/-- Directed edge `0 → 1` only. -/
public def boundaryAdj : Fin 2 → Fin 2 → Bool
  | 0, 1 => true
  | _, _ => false

/-- Both endpoints OR-positive, on different bit columns. -/
public def boundaryMarks : Fin 2 → Fin 2 → Bool
  | 0, 0 => true
  | 1, 1 => true
  | _, _ => false

/-- Only vertex `0` is OR-positive. -/
public def oneEndpointMarks : Fin 2 → Fin 2 → Bool
  | 0, 0 => true
  | _, _ => false

/-- Two true bits on vertex `0` and none on vertex `1`. -/
public def sameVertexMarks : Fin 2 → Fin 2 → Bool
  | 0, 0 => true
  | 0, 1 => true
  | _, _ => false

/-- The empty adjacency. -/
public def offEdgeAdj : Fin 2 → Fin 2 → Bool := fun _ _ => false

/-- Explicit OR-marked edge for the directed `n = 2` certificate. -/
public def boundaryEdge : OrMarkedEdge 2 boundaryAdj boundaryMarks where
  u := 0
  v := 1
  bitU := 0
  bitV := 1
  edge := rfl
  markU := rfl
  markV := rfl

/-- The opposite directed bit is absent, so the gadget is not using `adj v u`. -/
public theorem boundary_reverseAdj_absent : boundaryAdj 1 0 = false := by
  decide

/-- The reverse cycle's middle edge equals the forward directed bit. -/
public theorem boundary_reverse_middle_bit :
    gadgetAdjAt boundaryAdj boundaryMarks
      boundaryEdge.toReverseCycle.v2 boundaryEdge.toReverseCycle.v3
      = boundaryAdj 0 1 := by
  decide

/-- The two orientations are distinct vertex tuples on this certificate. -/
public theorem boundary_orientations_distinct :
    boundaryEdge.vertices .forward ≠ boundaryEdge.vertices .reverse := by
  intro h
  exact layer_ne_of_ne (by decide : (0 : Fin 4) ≠ 3) (congrArg Prod.fst h)

/-- Positive `GC ∘ OR` answer on the directed edge. -/
public theorem boundary_gcOr_true : gcOr boundaryAdj boundaryMarks = true := by
  decide

/-- The same positive answer written as `graphCollision` of `rowOr`. -/
public theorem boundary_graphCollision_true :
    graphCollision boundaryAdj (rowOr boundaryMarks) = true := by
  decide

/-- The packaged forward cycle is accepted by `cycle5ThroughStation`. -/
public theorem boundary_cycle_true :
    cycle5ThroughStation (gadgetAdjAt boundaryAdj boundaryMarks) = true :=
  (nonempty_stationCycle5_iff _).1 ⟨boundaryEdge.toForwardCycle⟩

/-- The packaged reverse cycle is accepted, despite `boundaryAdj 1 0 = false`. -/
public theorem boundary_reverse_cycle_true :
    cycle5ThroughStation (gadgetAdjAt boundaryAdj boundaryMarks) = true :=
  (nonempty_stationCycle5_iff _).1 ⟨boundaryEdge.toReverseCycle⟩

/-- One positive endpoint is not an OR-composed collision. -/
public theorem boundary_oneEndpoint_gcOr :
    gcOr boundaryAdj oneEndpointMarks = false := by
  decide

/-- One positive endpoint produces no station 5-cycle. -/
public theorem boundary_oneEndpoint_cycle :
    cycle5ThroughStation (gadgetAdjAt boundaryAdj oneEndpointMarks) = false := by
  rw [← gcOr_eq_cycle5ThroughStation_gadget]
  exact boundary_oneEndpoint_gcOr

/-- Two true bits on one vertex are not an OR-composed collision. -/
public theorem boundary_sameVertex_gcOr :
    gcOr boundaryAdj sameVertexMarks = false := by
  decide

/-- Two true bits on one vertex produce no station 5-cycle. -/
public theorem boundary_sameVertex_cycle :
    cycle5ThroughStation (gadgetAdjAt boundaryAdj sameVertexMarks) = false := by
  rw [← gcOr_eq_cycle5ThroughStation_gadget]
  exact boundary_sameVertex_gcOr

/-- Both endpoints OR-positive off every edge is not a collision. -/
public theorem boundary_offEdge_gcOr :
    gcOr offEdgeAdj boundaryMarks = false := by
  decide

/-- A fully marked non-edge produces no station 5-cycle. -/
public theorem boundary_offEdge_cycle :
    cycle5ThroughStation (gadgetAdjAt offEdgeAdj boundaryMarks) = false := by
  rw [← gcOr_eq_cycle5ThroughStation_gadget]
  exact boundary_offEdge_gcOr

end

end QuantumAlgorithmResearch.MarkedCollisionQuery

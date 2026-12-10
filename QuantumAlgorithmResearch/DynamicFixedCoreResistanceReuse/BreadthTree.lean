module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.RootedTreeCycles
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SizedBatchExecution
public import Init.Data.Vector.Lemmas

/-!

# Executable spanning-tree certificates from breadth-first parent discovery
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {n m w : ℕ}

/-- One candidate parent witnessed by an addressed input edge. -/
structure ParentArc (n m : ℕ) where
  edge : Fin m
  parent : Fin n
  forward : Bool

/-- The first discovery wave is recorded with the parent arc and is used as
its depth certificate. Once recorded, neither field changes. -/
structure BreadthLabel (n m : ℕ) where
  depth : ℕ
  arc : ParentArc n m

abbrev BreadthLabels (n m : ℕ) := Vector (Option (BreadthLabel n m)) n

def inspectArc (edges : Fin m → ConductanceEdge (Fin n) w)
    (labels : BreadthLabels n m) (v : Fin n) (e : Fin m) : Option (ParentArc n m) :=
  let row := edges e
  if row.source = v ∧ labels[row.target].isSome then some ⟨e, row.target, true⟩
  else if row.target = v ∧ labels[row.source].isSome then some ⟨e, row.source, false⟩
  else none

theorem inspectArc_some (edges : Fin m → ConductanceEdge (Fin n) w)
    (labels : BreadthLabels n m) (v : Fin n) (e : Fin m) (a : ParentArc n m)
    (h : inspectArc edges labels v e = some a) :
    ((edges a.edge).source, (edges a.edge).target) =
      (if a.forward then (v, a.parent) else (a.parent, v)) ∧ labels[a.parent].isSome := by
  unfold inspectArc at h
  dsimp only at h
  split at h
  · rename_i ht
    obtain rfl := Option.some.inj h
    exact ⟨by simp [ht.1], ht.2⟩
  · split at h
    · rename_i ht
      obtain rfl := Option.some.inj h
      exact ⟨by simp [ht.1], ht.2⟩
    · contradiction

/-- Find the first admissible parent and record the number of edges actually
inspected. Reaching the end of the scan uses no separate length traversal. -/
def findParentArc (edges : Fin m → ConductanceEdge (Fin n) w)
    (labels : BreadthLabels n m) (v : Fin n) : List (Fin m) → Option (ParentArc n m) × ℕ
  | [] => (none, 0)
  | e :: rest => match inspectArc edges labels v e with
    | some a => (some a, 1)
    | none =>
      let (found, count) := findParentArc edges labels v rest
      (found, count + 1)

theorem findParentArc_spec (edges : Fin m → ConductanceEdge (Fin n) w)
    (labels : BreadthLabels n m) (v : Fin n) (is : List (Fin m)) :
    (findParentArc edges labels v is).2 ≤ is.length ∧
    (∀ a, (findParentArc edges labels v is).1 = some a → ∃ e ∈ is, inspectArc edges labels v e = some a) ∧
    ((findParentArc edges labels v is).1 = none → ∀ e ∈ is, inspectArc edges labels v e = none) := by
  induction is with
  | nil => simp [findParentArc]
  | cons e rest ih =>
    cases he : inspectArc edges labels v e with
    | none =>
      simp only [findParentArc, he, List.length_cons, Nat.add_le_add_iff_right]
      refine ⟨ih.1, ?_, ?_⟩
      · intro a ha
        obtain ⟨i, hi, hFound⟩ := ih.2.1 a ha
        exact ⟨i, List.mem_cons_of_mem _ hi, hFound⟩
      · intro hn i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact he
        · exact ih.2.2 hn i hi
    | some first =>
      simp only [findParentArc, he, List.length_cons, Option.some.injEq, Option.some_ne_none,
        false_implies, and_true]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ h => ⟨e, List.mem_cons_self .., h ▸ he⟩⟩

/-- A materialized discovery wave examines an edge list only at unseen
vertices. The inspected-edge counts are stored alongside the actual labels. -/
def breadthWave (edges : Fin m → ConductanceEdge (Fin n) w) (d : ℕ)
    (labels : BreadthLabels n m) : Vector (Option (BreadthLabel n m) × ℕ) n :=
  Vector.ofFn fun v =>
    match labels[v] with
    | some a => (some a, 0)
    | none =>
      let (found, count) := findParentArc edges labels v (List.finRange m)
      (found.map (fun a => ⟨d + 1, a⟩), count)

def breadthLabels (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n) (e₀ : Fin m) :
    ℕ → BreadthLabels n m
  | 0 => Vector.ofFn fun v => if v = g then some ⟨0, ⟨e₀, g, true⟩⟩ else none
  | d + 1 => (breadthWave edges d (breadthLabels edges g e₀ d)).map Prod.fst

theorem breadthWave_probes (edges : Fin m → ConductanceEdge (Fin n) w) (d : ℕ)
    (labels : BreadthLabels n m) (v : Fin n) : (breadthWave edges d labels)[v.val].2 ≤ m := by
  rw [breadthWave, Vector.getElem_ofFn]
  cases h : labels[v] with
  | none => simpa only [h, List.length_finRange] using (findParentArc_spec edges labels v (List.finRange m)).1
  | some a => simp

theorem breadthLabels_persists (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (e₀ : Fin m) (d : ℕ) (v : Fin n) (a : BreadthLabel n m)
    (h : (breadthLabels edges g e₀ d)[v.val] = some a) :
    (breadthLabels edges g e₀ (d + 1))[v.val] = some a := by
  simp [breadthLabels, breadthWave, h]

theorem breadthLabels_valid (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (e₀ : Fin m) (d : ℕ) (v : Fin n) (a : BreadthLabel n m)
    (h : (breadthLabels edges g e₀ d)[v.val] = some a) :
    a.depth ≤ d ∧ (v ≠ g →
      ((edges a.arc.edge).source, (edges a.arc.edge).target) =
        (if a.arc.forward then (v, a.arc.parent) else (a.arc.parent, v)) ∧
      ∃ b, (breadthLabels edges g e₀ d)[a.arc.parent.val] = some b ∧ b.depth < a.depth) := by
  induction d generalizing v a with
  | zero =>
    by_cases hv : v = g
    · subst v
      simp only [breadthLabels, Vector.getElem_ofFn, reduceIte, Option.some.injEq] at h
      subst a
      simp
    · simp [breadthLabels, hv] at h
  | succ d ih =>
    let prior := breadthLabels edges g e₀ d
    have hStep : (breadthWave edges d prior)[v.val].1 = some a := by simpa only [breadthLabels, Vector.getElem_map] using h
    cases hv : prior[v.val] with
    | some b =>
      have hh : b = a := by simpa [breadthWave, hv] using hStep
      subst b
      obtain ⟨hDepth, hParent⟩ := ih v a hv
      refine ⟨hDepth.trans (Nat.le_succ _), fun hng => ?_⟩
      obtain ⟨hEnds, b, hb, hLess⟩ := hParent hng
      exact ⟨hEnds, b, breadthLabels_persists edges g e₀ d a.arc.parent b hb, hLess⟩
    | none =>
      let scan := findParentArc edges prior v (List.finRange m)
      have hFound : scan.1.map (fun arc => ⟨d + 1, arc⟩) = some a := by
        simpa [breadthWave, hv] using hStep
      obtain ⟨arc, hArc, hEq⟩ := Option.map_eq_some_iff.mp hFound
      subst a
      obtain ⟨i, _, hi⟩ := (findParentArc_spec edges prior v (List.finRange m)).2.1 arc hArc
      obtain ⟨hEnds, hb⟩ := inspectArc_some edges prior v i arc hi
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
      exact ⟨le_rfl, fun _ => ⟨hEnds, b, breadthLabels_persists edges g e₀ d arc.parent b hb,
        (ih arc.parent b hb).1.trans_lt (Nat.lt_succ_self d)⟩⟩

/-- An adjacent vertex is discovered by the next wave if the preceding
vertex of a route has already been reached. -/
theorem breadthLabels_adjacent (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (e₀ : Fin m) (d : ℕ) {u v : Fin n}
    (hu : (breadthLabels edges g e₀ d)[u.val].isSome) (hadj : WordAdjacent edges u v) :
    (breadthLabels edges g e₀ (d + 1))[v.val].isSome := by
  let prior := breadthLabels edges g e₀ d
  cases hv : prior[v.val] with
  | some a =>
    simp [breadthLabels_persists edges g e₀ d v a hv]
  | none =>
    have hSome (i : Fin m) (hInspect : (inspectArc edges prior v i).isSome) :
        (breadthLabels edges g e₀ (d + 1))[v.val].isSome := by
      have hLookup := (findParentArc_spec edges prior v (List.finRange m)).2.2
      have hi : i ∈ List.finRange m := List.mem_finRange _
      have hn : (findParentArc edges prior v (List.finRange m)).1 ≠ none := by
        intro hn
        rw [hLookup hn i hi] at hInspect
        contradiction
      rw [breadthLabels, Vector.getElem_map, breadthWave, Vector.getElem_ofFn]
      change (match prior[v.val] with
        | some a => (some a, 0)
        | none => (Option.map (fun a => ⟨d + 1, a⟩) (findParentArc edges prior v (List.finRange m)).1,
            (findParentArc edges prior v (List.finRange m)).2)).1.isSome = true
      rw [hv]
      simpa only [Option.isSome_map] using Option.isSome_iff_ne_none.mpr hn
    obtain ⟨i, _, hEnds | hEnds⟩ := hadj
    · apply hSome i
      simp [inspectArc, hEnds.1, hEnds.2, hv, show prior[u.val].isSome from hu]
    · apply hSome i
      simp [inspectArc, hEnds.1, hEnds.2, show prior[u.val].isSome from hu]

theorem breadthLabels_reaches (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (e₀ : Fin m) {v : Fin n} {d : ℕ} (route : GroundRoute edges g v d) :
    (breadthLabels edges g e₀ d)[v.val].isSome := by
  induction route with
  | here => simp [breadthLabels]
  | next _ hadj ih => exact breadthLabels_adjacent edges g e₀ _ ih hadj

theorem breadthLabels_reaches_by (edges : Fin m → ConductanceEdge (Fin n) w)
    (g : Fin n) (e₀ : Fin m) (L : ℕ) (v : Fin n) (h : ∃ d ≤ L, GroundRoute edges g v d) :
    (breadthLabels edges g e₀ L)[v.val].isSome := by
  obtain ⟨d, hd, route⟩ := h
  have hFound := breadthLabels_reaches edges g e₀ route
  induction L, hd using Nat.le_induction with
  | base => exact hFound
  | succ k _ ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ih
    simp [breadthLabels_persists edges g e₀ k v a ha]

/-- A fixed finite breadth schedule constructs a verified spanning tree of
every input whose vertices are within the route bound. It makes no stretch
claim. The parent certificates are erased when the table is executed. -/
def breadthTree (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (e₀ : Fin m) (L : ℕ) (routes : ∀ v, ∃ d ≤ L, GroundRoute edges g v d) :
    RootedEdgeTree (Fin n) (Fin m) L :=
  let labels := breadthLabels edges g e₀ L
  let label (v : Fin n) := labels[v.val].get (breadthLabels_reaches_by edges g e₀ L v (routes v))
  have hLabel (v : Fin n) : labels[v.val] = some (label v) := (Option.some_get _).symm
  { ground := g
    source := fun i => (edges i).source
    target := fun i => (edges i).target
    parent := fun v => (label v).arc.parent
    parentEdge := fun v => (label v).arc.edge
    forward := fun v => (label v).arc.forward
    depth := fun v => (label v).depth
    depth_le := fun v => (breadthLabels_valid edges g e₀ L v (label v) (hLabel v)).1
    depth_decreases := fun v hv => by
      obtain ⟨_, b, hb, hDepth⟩ := (breadthLabels_valid edges g e₀ L v (label v) (hLabel v)).2 hv
      rw [hLabel] at hb
      rwa [← Option.some.inj hb] at hDepth
    oriented := fun v hv => ((breadthLabels_valid edges g e₀ L v (label v) (hLabel v)).2 hv).1 }

namespace RootedEdgeTree

variable {height : ℕ} (T : RootedEdgeTree (Fin n) (Fin m) height)

/-- Scan the edge addresses for those absent from the parent table. This
also preserves the separate addresses of parallel edges. -/
def collectChords : SizedBatch (Fin m) :=
  let vertices := List.finRange n
  let cols := (List.finRange m).filter fun e =>
    vertices.all fun v => decide (v = T.ground ∨ T.parentEdge v ≠ e)
  SizedBatch.inspect cols

theorem collectChords_nodup : (T.collectChords.rows).Nodup :=
  (List.nodup_finRange m).filter _

/-- Address the collected chord list using the cardinality returned by its
counting traversal. The index conversion is erased during execution. -/
def chordAddress : Fin T.collectChords.size ↪ Fin m where
  toFun i := T.collectChords.rows.get (i.cast T.collectChords.correctSize.symm)
  inj' i j hij := by
    have h := (List.Nodup.get_inj_iff T.collectChords_nodup).mp hij
    exact Fin.ext (congrArg (fun a : Fin T.collectChords.rows.length => a.val) h)

theorem chordAddress_range (e : Fin m) :
    e ∈ Set.range T.chordAddress ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e := by
  have hRange : e ∈ Set.range T.chordAddress ↔ e ∈ T.collectChords.rows := by
    constructor
    · rintro ⟨i, rfl⟩
      exact List.get_mem _ _
    · intro h
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
      exact ⟨i.cast T.collectChords.correctSize, hi⟩
  rw [hRange]
  simp only [collectChords, SizedBatch.inspect, List.mem_filter, List.mem_finRange, List.all_eq_true,
    decide_eq_true_eq, forall_const, true_and]
  exact forall_congr' fun v => or_iff_not_imp_left

end RootedEdgeTree

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

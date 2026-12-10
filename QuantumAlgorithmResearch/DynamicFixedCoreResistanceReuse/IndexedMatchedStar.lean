module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPivotGraph
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingSchedule
import Std.Data.TreeMap.Lemmas

/-!

# Precision on the matched addresses of an indexed star
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

namespace IndexedPivotGraph

variable {n p q b d : ℕ}

/-- Use the exact rational shadow and the actual packed incidence
table as the two sides of a floating ticket draw. -/
def actualFloatingStar (entries : Vector (PivotNeighbor n p q) (d + 1))
    (exactWeight : Fin (d + 1) → ℚ)
    (positive : 0 < ticketTotal (rationalTickets exactWeight)) : FloatingStar p q :=
  ⟨d, exactWeight, entries.map PivotNeighbor.weight, positive⟩

/-- A bound on the degree and mantissa precision suffices for the
production ticket total to fit the allotted random word. -/
theorem actualFloatingStar_width (entries : Vector (PivotNeighbor n p q) (d + 1))
    (exactWeight : Fin (d + 1) → ℚ)
    (positive : 0 < ticketTotal (rationalTickets exactWeight))
    (width : (d + 1) * 2 ^ (p + 1) ≤ 2 ^ b) :
    ticketTotal (actualFloatingStar entries exactWeight positive).rightScores ≤ 2 ^ b := by
  let weights := entries.map PivotNeighbor.weight
  have spec := prepareFloatingTickets_spec weights
  rw [ticketTotal_eq]
  change (∑ i : Fin (d + 1), (prepareFloatingTickets weights).1.2.1[i]) ≤ _
  rw [← spec.2.1]
  exact spec.2.2.2.1.trans width

/-- The exact and packed updates address the same endpoints. With a
one-step exponent reserve, a matching draw cannot fail at the write,
and the new occurrence retains the stated fraction of the exact weight. -/
theorem drawStar_matched (entries : Vector (PivotNeighbor n p q) (d + 1))
    (scores : ScoreTree (Fin (d + 1))) (weighted uniform : List (BitVec b))
    (graph : IndexedPivotGraph n p q) (shadow : Fin (d + 1) → ℚ)
    (i j : Fin (d + 1))
    (weightedEq : (drawScoreTree scores weighted).1.1 = some i)
    (uniformEq : (boundedModuloDraw (d + 1) uniform).1 = some j)
    (lo hi : ℤ) (hLo : -((2 : ℤ) ^ q) ≤ lo - 1) (hHi : hi < (2 : ℤ) ^ q)
    (exponents : ∀ a : Fin (d + 1),
      lo ≤ entries[a].weight.decode.exponent ∧ entries[a].weight.decode.exponent ≤ hi)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l)
    (close : ∀ a : Fin (d + 1), (FloatPair.mk entries[a].weight.decode (shadow a)).close l) :
    let pair := (FloatPair.mk entries[i].weight.decode (shadow i)).combine
      (FloatPair.mk entries[j].weight.decode (shadow j))
    let packed := PackedConductance.encode q pair.rounded
    let edge : PivotEdge n p q := ⟨entries[i].vertex, entries[j].vertex, packed⟩
    drawStar entries scores weighted uniform graph = some (graph.insert edge) ∧
      (FloatPair.mk packed.decode pair.exactWeight).close (ConductanceFloat.retention p * l) ∧
      lo - 1 ≤ packed.decode.exponent ∧ packed.decode.exponent ≤ hi := by
  let pair := (FloatPair.mk entries[i].weight.decode (shadow i)).combine
    (FloatPair.mk entries[j].weight.decode (shadow j))
  let packed := PackedConductance.encode q pair.rounded
  have stable : lo - 1 ≤ pair.rounded.exponent ∧ pair.rounded.exponent ≤ hi := by
    have h := ConductanceFloat.harmonic_exponent entries[i].weight.decode entries[j].weight.decode
    exact ⟨(sub_le_sub_right (le_min (exponents i).1 (exponents j).1) 1).trans h.1,
      h.2.trans ((min_le_left _ _).trans (exponents i).2)⟩
  have decode : packed.decode = pair.rounded :=
    PackedConductance.decode_encode _ (hLo.trans stable.1) (stable.2.trans_lt hHi)
  have packExponent : packed.exponent.toInt = pair.rounded.exponent :=
    congrArg ConductanceFloat.exponent decode
  dsimp only
  refine ⟨?_, ?_⟩
  · have eval : drawStar entries scores weighted uniform graph =
        if entries[i].vertex = entries[j].vertex then some graph
        else if packed.exponent.toInt ≠ pair.rounded.exponent then none
        else some (graph.insert ⟨entries[i].vertex, entries[j].vertex, packed⟩) := by
      unfold drawStar
      rw [weightedEq, uniformEq]
      rfl
    rw [eval, packExponent]
    by_cases loops : entries[i].vertex = entries[j].vertex
    · rw [ite_eq_left loops]
      congr 1
      symm
      exact ite_eq_left loops
    · rw [ite_eq_right loops, ite_eq_right (not_not.mpr rfl)]
  · change (FloatPair.mk packed.decode pair.exactWeight).close (ConductanceFloat.retention p * l) ∧
      lo - 1 ≤ packed.decode.exponent ∧ packed.decode.exponent ≤ hi
    rw [decode]
    exact ⟨FloatPair.combine_close _ _ l hl hp (close i) (close j), stable⟩

/-- The rational shadow is indexed by copy ID. Its error and exponent
interval apply to both incidences of every live occurrence. -/
def MatchesWeights (graph : IndexedPivotGraph n p q) (shadow : ℕ → ℚ) (l : ℝ) (lo hi : ℤ) : Prop :=
  ∀ (v : Fin n) (id : ℕ) (entry : PivotNeighbor n p q), graph.rows[v][id]? = some entry →
    id < graph.nextId ∧ (FloatPair.mk entry.weight.decode (shadow id)).close l ∧
      lo ≤ entry.weight.decode.exponent ∧ entry.weight.decode.exponent ≤ hi

/-- An erased incidence can never introduce a new copy into a row. -/
private theorem erase_preserves_entry
    (rows : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n)
    (v u : Fin n) (removed id : ℕ) (entry : PivotNeighbor n p q)
    (found : (rows.set v (rows[v].erase removed))[u][id]? = some entry) :
    rows[u][id]? = some entry := by
  change (rows.set v (rows[v].erase removed))[u.val][id]? = some entry at found
  by_cases h : v = u
  · subst u
    rw [Vector.getElem_set_self, Std.TreeMap.getElem?_erase] at found
    split at found
    · contradiction
    · exact found
  · rw [Vector.getElem_set_ne _ _ (fun he => h (Fin.ext he))] at found
    exact found

/-- Star deletion retains only previous copy IDs and their original
rational shadows, even with parallel copies at the same neighbor. -/
theorem matchesWeights_unlink (graph : IndexedPivotGraph n p q) (v : Fin n)
    (shadow : ℕ → ℚ) (l : ℝ) (lo hi : ℤ) (matched : graph.MatchesWeights shadow l lo hi) :
    (graph.unlink v).1.MatchesWeights shadow l lo hi := by
  let step (state : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n × Array (PivotNeighbor n p q))
      (e : ℕ × PivotNeighbor n p q) :=
    (state.1.set e.2.vertex (state.1[e.2.vertex].erase e.1), state.2.push e.2)
  have kept (items : List (ℕ × PivotNeighbor n p q))
      (state : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n × Array (PivotNeighbor n p q))
      (u : Fin n) (id : ℕ) (entry : PivotNeighbor n p q) :
      (items.foldl step state).1[u][id]? = some entry → state.1[u][id]? = some entry := by
    induction items generalizing state with
    | nil => exact fun h => h
    | cons item tail ih =>
      intro found
      exact erase_preserves_entry state.1 item.2.vertex u item.1 id entry
        (ih (step state item) found)
  intro u id entry found
  have rowEq : (graph.unlink v).1.rows =
      ((graph.rows[v]).toList.foldl step (graph.rows.set v ∅, Array.mkEmpty (graph.rows[v]).size)).1 := by
    simp only [unlink, Std.TreeMap.foldl_eq_foldl_toList, step]
  rw [rowEq] at found
  have inBase := kept _ _ u id entry found
  change (graph.rows.set v ∅)[u.val][id]? = some entry at inBase
  have before : graph.rows[u][id]? = some entry := by
    by_cases h : v = u
    · subst u
      rw [Vector.getElem_set_self, Std.TreeMap.getElem?_emptyc] at inBase
      contradiction
    · rwa [Vector.getElem_set_ne _ _ (fun he => h (Fin.ext he))] at inBase
  exact matched u id entry before

/-- Reading any incidence after a nonloop insertion finds either
the fresh copy or an unchanged older copy at the same address. -/
theorem insert_lookup (graph : IndexedPivotGraph n p q) (edge : PivotEdge n p q)
    (nonloop : edge.source ≠ edge.target) (v : Fin n) (id : ℕ) (entry : PivotNeighbor n p q)
    (found : (graph.insert edge).rows[v][id]? = some entry) :
    (id = graph.nextId ∧ entry.weight = edge.weight) ∨ graph.rows[v][id]? = some entry := by
  let fresh := graph.nextId
  let rows := graph.rows
  let left := rows[edge.source].insert fresh ⟨edge.target, edge.weight⟩
  let right := rows[edge.target].insert fresh ⟨edge.source, edge.weight⟩
  simp only [insert, ite_eq_right nonloop] at found
  change ((rows.set edge.source left).set edge.target right)[v.val][id]? = some entry at found
  have onEndpoint (u x : Fin n) (hit :
      (rows[u].insert fresh ⟨x, edge.weight⟩)[id]? = some entry) :
      (id = fresh ∧ entry.weight = edge.weight) ∨ rows[u][id]? = some entry := by
    rw [Std.TreeMap.getElem?_insert] at hit
    split at hit
    · rename_i heq
      have same : fresh = id := compare_eq_iff_eq.mp heq
      cases hit
      exact Or.inl ⟨same.symm, rfl⟩
    · exact Or.inr hit
  by_cases ht : edge.target = v
  · subst v
    rw [Vector.getElem_set_self] at found
    exact onEndpoint edge.target edge.source found
  · rw [Vector.getElem_set_ne _ _ (fun he => ht (Fin.ext he))] at found
    by_cases hs : edge.source = v
    · subst v
      rw [Vector.getElem_set_self] at found
      exact onEndpoint edge.source edge.target found
    · rw [Vector.getElem_set_ne _ _ (fun he => hs (Fin.ext he))] at found
      exact Or.inr found

/-- Extend the exact shadow at the fresh ID, preserving the existing
incidence invariant. Loops update no incidence. -/
theorem matchesWeights_insert (graph : IndexedPivotGraph n p q) (edge : PivotEdge n p q)
    (shadow : ℕ → ℚ) (l : ℝ) (lo hi : ℤ) (exactWeight : ℚ)
    (matched : graph.MatchesWeights shadow l lo hi)
    (close : (FloatPair.mk edge.weight.decode exactWeight).close l)
    (range : lo ≤ edge.weight.decode.exponent ∧ edge.weight.decode.exponent ≤ hi) :
    (graph.insert edge).MatchesWeights (Function.update shadow graph.nextId exactWeight) l lo hi := by
  by_cases loops : edge.source = edge.target
  · rw [show graph.insert edge = graph from ite_eq_left loops]
    intro v i entry indexed
    obtain ⟨old, bound, hExp⟩ := matched v i entry indexed
    exact ⟨old, by simpa only [Function.update_of_ne old.ne] using bound, hExp⟩
  · have advanced : (graph.insert edge).nextId = graph.nextId + 1 := by simp only [insert, ite_eq_right loops]
    intro v i entry indexed
    rcases insert_lookup graph edge loops v i entry indexed with ⟨fresh, weight⟩ | kept
    · subst i
      refine ⟨by rw [advanced]; omega, ?_, ?_⟩
      · simpa only [weight, Function.update_self] using close
      · simpa only [weight] using range
    · obtain ⟨old, bound, hExp⟩ := matched v i entry kept
      refine ⟨by rw [advanced]; omega, ?_, hExp⟩
      simpa only [Function.update_of_ne old.ne] using bound

/-- Exact lookup order of the saved star. Parallel copies keep their
position in the TreeMap enumeration even if their packed rows agree. -/
theorem unlink_saved_rows (graph : IndexedPivotGraph n p q) (v : Fin n) :
    (graph.unlink v).2.toList = graph.rows[v].toList.map Prod.snd := by
  let step (state : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n × Array (PivotNeighbor n p q))
      (e : ℕ × PivotNeighbor n p q) :=
    (state.1.set e.2.vertex (state.1[e.2.vertex].erase e.1), state.2.push e.2)
  have ordered (items : List (ℕ × PivotNeighbor n p q))
      (state : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n × Array (PivotNeighbor n p q)) :
      (items.foldl step state).2.toList = state.2.toList ++ items.map Prod.snd := by
    induction items generalizing state with
    | nil => simp
    | cons item items ih =>
      rw [List.foldl_cons, ih]
      simp only [step, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]
  change (graph.rows[v].foldl (fun state id row => step state (id, row))
    (graph.rows.set v ∅, Array.mkEmpty graph.rows[v].size)).2.toList = _
  rw [Std.TreeMap.foldl_eq_foldl_toList, ordered]
  simp

/-- A less precise bound and a wider exponent range also describe
the same already-present incidences. -/
theorem matchesWeights_weaken (graph : IndexedPivotGraph n p q) (shadow : ℕ → ℚ)
    {l l' : ℝ} {lo lo' hi : ℤ} (hPrecision : l' ≤ l) (hFloor : lo' ≤ lo)
    (matched : graph.MatchesWeights shadow l lo hi) :
    graph.MatchesWeights shadow l' lo' hi := by
  intro v id entry found
  obtain ⟨hId, ⟨lower, upper⟩, hLo, hHi⟩ := matched v id entry found
  have nonneg : 0 ≤ (shadow id : ℝ) := (show 0 ≤ entry.weight.decode.value by
    unfold ConductanceFloat.value
    positivity).trans upper
  exact ⟨hId, ⟨(mul_le_mul_of_nonneg_right hPrecision nonneg).trans lower, upper⟩,
    hFloor.trans hLo, hHi⟩

/-- A bag uses the same saved star at every paired address. A matching
prefix of that bag consumes precisely those physical pairs and keeps
the graph invariant, with one harmonic loss for each new copy. -/
theorem drawStar_bag_matched (entries : Vector (PivotNeighbor n p q) (d + 1))
    (scores : ScoreTree (Fin (d + 1))) (graph : IndexedPivotGraph n p q)
    (starShadow : Fin (d + 1) → ℚ) (graphShadow : ℕ → ℚ)
    (count : ℕ) (tapes : Fin count → List (BitVec b) × List (BitVec b))
    (weighted uniform : Fin count → Fin (d + 1))
    (leftEq : ∀ j, (drawScoreTree scores (tapes j).1).1.1 = some (weighted j))
    (rightEq : ∀ j, (boundedModuloDraw (d + 1) (tapes j).2).1 = some (uniform j))
    (lo hi : ℤ) (hLo : -((2 : ℤ) ^ q) ≤ lo - 1) (hHi : hi < (2 : ℤ) ^ q)
    (exponents : ∀ a : Fin (d + 1),
      lo ≤ entries[a].weight.decode.exponent ∧ entries[a].weight.decode.exponent ≤ hi)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l)
    (close : ∀ a : Fin (d + 1), (FloatPair.mk entries[a].weight.decode (starShadow a)).close l)
    (matched : graph.MatchesWeights graphShadow (ConductanceFloat.retention p * l) (lo - 1) hi) :
    ∃ (out : IndexedPivotGraph n p q) (shadow : ℕ → ℚ),
      Fin.foldl count (fun state j => state.bind fun current =>
        drawStar entries scores (tapes j).1 (tapes j).2 current) (some graph) = some out ∧
      out.MatchesWeights shadow (ConductanceFloat.retention p * l) (lo - 1) hi := by
  induction count with
  | zero => exact ⟨graph, graphShadow, rfl, matched⟩
  | succ count ih =>
    obtain ⟨old, shadow, runEq, hMatched⟩ := ih (fun j => tapes j.castSucc) (fun j => weighted j.castSucc)
      (fun j => uniform j.castSucc) (fun j => leftEq j.castSucc) (fun j => rightEq j.castSucc)
    let last := Fin.last count
    let a := weighted last
    let b := uniform last
    let pair := (FloatPair.mk entries[a].weight.decode (starShadow a)).combine
      (FloatPair.mk entries[b].weight.decode (starShadow b))
    let edge : PivotEdge n p q := ⟨entries[a].vertex, entries[b].vertex, PackedConductance.encode q pair.rounded⟩
    obtain ⟨output, accuracy, range⟩ :=
      drawStar_matched entries scores (tapes last).1 (tapes last).2 old starShadow a b
        (leftEq last) (rightEq last) lo hi hLo hHi exponents hp l hl close
    refine ⟨old.insert edge, Function.update shadow old.nextId pair.exactWeight, ?_, ?_⟩
    · rw [Fin.foldl_succ_last, runEq, Option.bind_some]
      exact output
    · exact matchesWeights_insert old edge shadow _ _ _ pair.exactWeight hMatched accuracy range

/-- Every saved position recovers the exact original copy ID from the
same ordered adjacency row that the physical step traverses. -/
theorem unlink_saved_copy (graph : IndexedPivotGraph n p q) (v : Fin n) :
    ∃ copy : Fin (graph.unlink v).2.size → ℕ, ∀ i,
      graph.rows[v][copy i]? = some ((graph.unlink v).2[i]) := by
  let saved := (graph.unlink v).2
  let row := graph.rows[v].toList
  have ordered : saved.toList = row.map Prod.snd := unlink_saved_rows graph v
  have size : saved.size = row.length := by
    simpa only [Array.length_toList, List.length_map] using congrArg List.length ordered
  let original (i : Fin saved.size) : ℕ × PivotNeighbor n p q :=
    row[i.val]'(size ▸ i.isLt)
  refine ⟨fun i => (original i).1, ?_⟩
  intro i
  have paired : (original i).2 = saved[i] := by
    have h := congrArg (fun (items : List (PivotNeighbor n p q)) => items[i.val]?) ordered
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem i.isLt, List.getElem?_map,
      List.getElem?_eq_getElem (size ▸ i.isLt), Option.map_some, Option.some.injEq] at h
    exact h.symm
  rw [← paired]
  apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
  change original i ∈ row
  exact List.getElem_mem _

/-- The saved nonempty incidence array supplies a positive rational
shadow and the width and precision inputs of the floating schedule. -/
theorem unlink_matched_star (graph : IndexedPivotGraph n p q) (v : Fin n)
    (size : (graph.unlink v).2.size = d + 1)
    (shadow : ℕ → ℚ) (l : ℝ) (lo hi : ℤ)
    (matched : graph.MatchesWeights shadow l lo hi)
    (width : (d + 1) * 2 ^ (p + 1) ≤ 2 ^ b) :
    let entries : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
    ∃ (exactWeight : Fin (d + 1) → ℚ)
      (positive : 0 < ticketTotal (rationalTickets exactWeight)),
      ticketTotal (actualFloatingStar entries exactWeight positive).rightScores ≤ 2 ^ b ∧
      ∀ i : Fin (d + 1), 0 < exactWeight i ∧
        (FloatPair.mk entries[i].weight.decode (exactWeight i)).close l ∧
        lo ≤ entries[i].weight.decode.exponent ∧ entries[i].weight.decode.exponent ≤ hi := by
  let entries : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
  obtain ⟨copy, indexed⟩ := unlink_saved_copy graph v
  let exactWeight (i : Fin (d + 1)) := shadow (copy (i.cast size.symm))
  have close (i : Fin (d + 1)) :
      (FloatPair.mk entries[i].weight.decode (exactWeight i)).close l ∧
        lo ≤ entries[i].weight.decode.exponent ∧ entries[i].weight.decode.exponent ≤ hi :=
    (matched v _ _ (indexed (i.cast size.symm))).2
  have hPos (i : Fin (d + 1)) : 0 < exactWeight i := by
    have physical : 0 < entries[i].weight.decode.value := by
      unfold ConductanceFloat.value
      have mantissa : 0 < entries[i].weight.decode.mantissa.toNat :=
        (Nat.two_pow_pos p).trans_le entries[i].weight.decode.normalized
      positivity
    exact_mod_cast physical.trans_le (close i).1.2
  have hCount : 0 < ticketTotal (rationalTickets exactWeight) := by
    have product : 0 < rationalTicketScale exactWeight := by
      unfold rationalTicketScale
      exact Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (exactWeight i).den_nz
    have row : 0 < rationalTickets exactWeight 0 := by
      have productReal : (0 : ℝ) < rationalTicketScale exactWeight := by exact_mod_cast product
      have weightReal : (0 : ℝ) < exactWeight 0 := by exact_mod_cast hPos 0
      have h : (0 : ℝ) < rationalTickets exactWeight 0 := by
        rw [rationalTickets_exact exactWeight (fun i => (hPos i).le)]
        exact mul_pos productReal weightReal
      exact_mod_cast h
    rw [ticketTotal_eq]
    exact row.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  exact ⟨exactWeight, hCount, actualFloatingStar_width entries exactWeight hCount width, fun i =>
    ⟨hPos i, close i⟩⟩

/-- The nonempty branch runs the fixed saved star with its installed
sampler and leaves each draw at its original tape address. -/
theorem runSavedStar_nonempty (kept : IndexedPivotGraph n p q)
    (entries : Array (PivotNeighbor n p q)) (size : entries.size = d + 1)
    (tapes : ℕ → List (BitVec b) × List (BitVec b)) :
    let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨entries, size⟩
    runSavedStar kept entries tapes =
      Fin.foldl (d + 1) (fun state j => state.bind fun current =>
        drawStar star (starSampler star) (tapes j.val).1 (tapes j.val).2 current) (some kept) := by
  dsimp only
  unfold runSavedStar
  split
  · omega
  · rename_i d' h
    have same : d' = d := by omega
    subst d'
    rfl

/-- Transfer the matched-bag invariant through the actual production
pivot once its weighted and uniform draws agree with the shadow choices. -/
theorem eliminate_matched_nonempty (graph : IndexedPivotGraph n p q) (v : Fin n)
    (allowance : ℕ) (enough : graph.rows[v].size ≤ allowance)
    (size : (graph.unlink v).2.size = d + 1)
    (tapes : ℕ → List (BitVec b) × List (BitVec b))
    (graphShadow : ℕ → ℚ) (starShadow : Fin (d + 1) → ℚ)
    (lo hi : ℤ) (hLo : -((2 : ℤ) ^ q) ≤ lo - 1) (hHi : hi < (2 : ℤ) ^ q)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l) (matched : graph.MatchesWeights graphShadow l lo hi) :
    let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
    (∀ a : Fin (d + 1),
      lo ≤ star[a].weight.decode.exponent ∧ star[a].weight.decode.exponent ≤ hi) →
    (∀ a : Fin (d + 1), (FloatPair.mk star[a].weight.decode (starShadow a)).close l) →
    (∃ weighted uniform : Fin (d + 1) → Fin (d + 1),
      (∀ j, (drawScoreTree (starSampler star) (tapes j.val).1).1.1 = some (weighted j)) ∧
      (∀ j, (boundedModuloDraw (d + 1) (tapes j.val).2).1 = some (uniform j))) →
    ∃ out shadow, (graph.eliminate v allowance tapes).1 = some out ∧
      out.MatchesWeights shadow (ConductanceFloat.retention p * l) (lo - 1) hi := by
  let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
  dsimp only
  intro exponents close chosen
  obtain ⟨weighted, uniform, wEq, uEq⟩ := chosen
  have hRet : ConductanceFloat.retention p ≤ 1 := sub_le_self _ (by positivity)
  have keep := matchesWeights_weaken _ _ (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hRet hl.le)
    (sub_le_self lo Int.one_nonneg) (matchesWeights_unlink graph v graphShadow l lo hi matched)
  obtain ⟨out, shadow, runEq, hNew⟩ :=
    drawStar_bag_matched star (starSampler star) (graph.unlink v).1 starShadow graphShadow (d + 1)
      (fun j => tapes j.val) weighted uniform wEq uEq lo hi hLo hHi exponents hp l hl close keep
  refine ⟨out, shadow, ?_, hNew⟩
  simp only [eliminate, ite_eq_right (Nat.not_lt.mpr enough)]
  rw [runSavedStar_nonempty _ _ size]
  exact runEq

/-- A matched pivot uses the exact shadow recovered from its current
adjacency row. Degree zero skips sampling and preserves that shadow.
On a nonempty star the word-fit bound comes from the saved row size. -/
theorem eliminate_preserves_matched (graph : IndexedPivotGraph n p q) (v : Fin n)
    (allowance : ℕ) (enough : graph.rows[v].size ≤ allowance)
    (width : (graph.unlink v).2.size * 2 ^ (p + 1) ≤ 2 ^ b)
    (tapes : ℕ → List (BitVec b) × List (BitVec b))
    (graphShadow : ℕ → ℚ) (lo hi : ℤ)
    (hLo : -((2 : ℤ) ^ q) ≤ lo - 1) (hHi : hi < (2 : ℤ) ^ q)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l) (matched : graph.MatchesWeights graphShadow l lo hi)
    (agreed : ∀ d (size : (graph.unlink v).2.size = d + 1),
      let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
      ∃ weighted uniform : Fin (d + 1) → Fin (d + 1),
        (∀ j, (drawScoreTree (starSampler star) (tapes j.val).1).1.1 = some (weighted j)) ∧
        (∀ j, (boundedModuloDraw (d + 1) (tapes j.val).2).1 = some (uniform j))) :
    ∃ out shadow, (graph.eliminate v allowance tapes).1 = some out ∧
      out.MatchesWeights shadow (ConductanceFloat.retention p * l) (lo - 1) hi := by
  cases size : (graph.unlink v).2.size with
  | zero =>
    refine ⟨(graph.unlink v).1, graphShadow, ?_, ?_⟩
    · simp only [eliminate, ite_eq_right (Nat.not_lt.mpr enough)]
      unfold runSavedStar
      split
      · rfl
      · omega
    · have hRet : ConductanceFloat.retention p ≤ 1 := sub_le_self _ (by positivity)
      exact matchesWeights_weaken _ _ (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hRet hl.le)
        (sub_le_self lo Int.one_nonneg) (matchesWeights_unlink graph v graphShadow l lo hi matched)
  | succ d =>
    have fits : (d + 1) * 2 ^ (p + 1) ≤ 2 ^ b := size ▸ width
    obtain ⟨exactWeight, _, _, numeric⟩ :=
      unlink_matched_star graph v size graphShadow l lo hi matched fits
    exact eliminate_matched_nonempty graph v allowance enough size tapes graphShadow exactWeight lo hi
      hLo hHi hp l hl matched (fun a => (numeric a).2.2) (fun a => (numeric a).2.1) (agreed d size)

/-- Local conditions of a successful matched pivot on the realized
prefix. The pivot and the two addresses for each star draw are the
literal outputs of the bounded samplers. -/
def MatchedPivot (graph : IndexedPivotGraph n p q) (live : Array (Fin n))
    (allowance : ℕ) (words : StepWords b) : Prop :=
  ∃ (choice : Fin live.size) (last : Fin n),
    (boundedModuloDraw live.size words.pivot).1 = some choice ∧ live.back? = some last ∧
    let v := live[choice]
    graph.rows[v].size ≤ allowance ∧
    (graph.unlink v).2.size * 2 ^ (p + 1) ≤ 2 ^ b ∧
    ∀ d (size : (graph.unlink v).2.size = d + 1),
      let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨(graph.unlink v).2, size⟩
      ∃ weighted uniform : Fin (d + 1) → Fin (d + 1),
        (∀ j, (drawScoreTree (starSampler star) (words.draws j.val).1).1.1 = some (weighted j)) ∧
        (∀ j, (boundedModuloDraw (d + 1) (words.draws j.val).2).1 = some (uniform j))

/-- The real indexed prefix has a rational copy-ID shadow at every
successful matched step. The exponent reserve and precision decay are
uniform in the maximum number of pivot bags. -/
theorem runPrefix_matchesWeights (initial : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b)
    (shadow : ℕ → ℚ) (lo hi : ℤ)
    (hLo : -((2 : ℤ) ^ q) ≤ lo - (eligible.size : ℤ)) (hHi : hi < (2 : ℤ) ^ q)
    (hp : 2 ≤ p) (l : ℝ) (hL : 0 < l) (initialMatch : initial.MatchesWeights shadow l lo hi)
    (agreed : ∀ i (within : i < eligible.size) graph live balance,
      initial.runPrefix eligible allowance words i = (some (graph, live), balance) →
      MatchedPivot graph live balance (words ⟨i, within⟩))
    (steps : ℕ) (within : steps ≤ eligible.size) :
    ∃ graph live balance shadow', initial.runPrefix eligible allowance words steps =
      (some (graph, live), balance) ∧
      graph.MatchesWeights shadow' (ConductanceFloat.retention p ^ steps * l) (lo - (steps : ℤ)) hi := by
  induction steps with
  | zero =>
    refine ⟨initial, eligible, allowance, shadow, ?_, ?_⟩
    · simp only [runPrefix, dite_eq_left (Nat.zero_le _), foldIndexedPrefix]
    · simpa only [pow_zero, one_mul, Nat.cast_zero, sub_zero] using initialMatch
  | succ i ih =>
    have more : i < eligible.size := within
    obtain ⟨prior, live, balance, priorShadow, hPrior, hShadow⟩ := ih more.le
    obtain ⟨j, last, pivot, back, room, width, draws⟩ := agreed i more prior live balance hPrior
    let tape := words ⟨i, more⟩
    have hFloor : -((2 : ℤ) ^ q) ≤ lo - (i : ℤ) - 1 := by
      have castBound : ((i + 1 : ℕ) : ℤ) ≤ (eligible.size : ℤ) := by exact_mod_cast within
      rw [Nat.cast_succ] at castBound
      omega
    have hPos : 0 < ConductanceFloat.retention p ^ i * l :=
      mul_pos (pow_pos (ConductanceFloat.retention_pos hp) _) hL
    obtain ⟨out, outShadow, hOut, invariant⟩ := eliminate_preserves_matched prior live[j] balance room width
      tape.draws priorShadow (lo - (i : ℤ)) hi hFloor hHi hp _ hPos hShadow draws
    let spent := (prior.eliminate live[j] balance tape.draws).2
    refine ⟨out, (live.set j last).pop, balance - spent, outShadow, ?_, ?_⟩
    · rw [runPrefix_succ initial eligible allowance words i more, hPrior]
      have hEval : prior.step live balance tape =
          (some (out, (live.set j last).pop), spent) := by
        simp only [step, pivot, back, spent, hOut, Option.map_some, tape]
      change (let (out, spent) := prior.step live balance tape; (out, balance - spent)) = _
      rw [hEval]
    · have exponent : lo - ((i + 1 : ℕ) : ℤ) = lo - (i : ℤ) - 1 := by rw [Nat.cast_succ]; omega
      simpa only [pow_succ', mul_assoc, exponent] using invariant

end IndexedPivotGraph
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

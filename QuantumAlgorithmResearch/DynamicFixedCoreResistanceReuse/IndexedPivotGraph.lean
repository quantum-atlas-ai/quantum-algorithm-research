module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingTickets
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingTicketCoupling
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IndexedPrefix
import Std.Data.TreeMap.Basic

/-!

# Addressed floating-point multigraph elimination
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- The two adjacency entries for one undirected copy share its ID.
Parallel copies have distinct addresses even when their weights agree. -/
structure PivotEdge (n p q : ℕ) where
  source : Fin n
  target : Fin n
  weight : PackedConductance p q

/-- A local adjacency entry points to the other end of its edge copy. -/
structure PivotNeighbor (n p q : ℕ) where
  vertex : Fin n
  weight : PackedConductance p q

/-- Each vertex owns a balanced map from live copy IDs to neighboring
vertices and conductances. New copies receive fresh IDs. -/
structure IndexedPivotGraph (n p q : ℕ) where
  rows : Vector (Std.TreeMap ℕ (PivotNeighbor n p q)) n
  nextId : ℕ

namespace IndexedPivotGraph

variable {n p q b : ℕ}

/-- Add one undirected copy, dropping loops since their energy vanishes. -/
def insert (graph : IndexedPivotGraph n p q) (edge : PivotEdge n p q) : IndexedPivotGraph n p q :=
  if edge.source = edge.target then graph else
  let ⟨rows, nextId⟩ := graph
  let left := rows[edge.source].insert nextId ⟨edge.target, edge.weight⟩
  let right := rows[edge.target].insert nextId ⟨edge.source, edge.weight⟩
  ⟨(rows.set edge.source left).set edge.target right, nextId + 1⟩

/-- Build the adjacency table from explicit copies, including any
duplication already performed for the leverage bound. -/
def build (edges : Array (PivotEdge n p q)) : IndexedPivotGraph n p q :=
  edges.foldl insert ⟨Vector.replicate n ∅, 0⟩

/-- Materialize the current graph just once, with one record per copy. -/
def edges (graph : IndexedPivotGraph n p q) : Array (ℕ × PivotEdge n p q) :=
  Fin.foldl n (fun acc v => graph.rows[v].foldl (fun out id row =>
    if v.val < row.vertex.val then out.push (id, ⟨v, row.vertex, row.weight⟩) else out) acc) #[]

/-- Read the row by increasing copy ID, and unlink only its reverse
incidences. The saved array supports direct weighted and uniform draws. -/
def unlink (graph : IndexedPivotGraph n p q) (v : Fin n) :
    IndexedPivotGraph n p q × Array (PivotNeighbor n p q) :=
  let row := graph.rows[v]
  let removed := row.foldl (fun state id other =>
    (state.1.set other.vertex (state.1[other.vertex].erase id), state.2.push other))
    (graph.rows.set v ∅, Array.mkEmpty row.size)
  (⟨removed.1, graph.nextId⟩, removed.2)

/-- Draw the weighted and uniform positions from the same saved row.
Return failure if either capped draw rejects or an exponent overflows. -/
def drawStar {d : ℕ} (entries : Vector (PivotNeighbor n p q) (d + 1))
    (scores : ScoreTree (Fin (d + 1))) (weighted uniform : List (BitVec b))
    (graph : IndexedPivotGraph n p q) : Option (IndexedPivotGraph n p q) := do
  let i ← (drawScoreTree scores weighted).1.1
  let j ← (boundedModuloDraw (d + 1) uniform).1
  let left := entries[i]
  let right := entries[j]
  if left.vertex = right.vertex then return graph
  let value := ConductanceFloat.harmonic left.weight.decode right.weight.decode
  let packed := PackedConductance.encode q value
  if packed.exponent.toInt ≠ value.exponent then none
  else some (graph.insert ⟨left.vertex, right.vertex, packed⟩)

/-- Install the score tree once for the packed, nonempty saved row. -/
def starSampler {d : ℕ} (star : Vector (PivotNeighbor n p q) (d + 1)) : ScoreTree (Fin (d + 1)) :=
  let scores := (prepareFloatingTickets (star.map PivotNeighbor.weight)).1.2.1
  (ScoreTree.install scores (Nat.log2 (d + 1) + 1)).1

/-- Empty stars need no draws. Nonempty stars retain one indexed table
through all of their paired weighted and uniform draws. -/
def runSavedStar (kept : IndexedPivotGraph n p q) (entries : Array (PivotNeighbor n p q))
    (tapes : ℕ → List (BitVec b) × List (BitVec b)) : Option (IndexedPivotGraph n p q) :=
  match h : entries.size with
  | 0 => some kept
  | d + 1 =>
    let star : Vector (PivotNeighbor n p q) (d + 1) := ⟨entries, h⟩
    let sampler := starSampler star
    Fin.foldl (d + 1) (fun state i => state.bind fun current =>
      let (weighted, uniform) := tapes i.val
      drawStar star sampler weighted uniform current) (some kept)

/-- Select the pivot before measuring its degree. The remaining
allowance caps the sum of degrees over all pivots, including the
failure branch. Each nonzero star consumes one pair of capped tapes
per removed copy. The sampler uses the production floating tickets. -/
def eliminate (graph : IndexedPivotGraph n p q) (v : Fin n) (allowance : ℕ)
    (tapes : ℕ → List (BitVec b) × List (BitVec b)) :
    Option (IndexedPivotGraph n p q) × ℕ :=
  let degree := graph.rows[v].size
  if degree > allowance then (none, 0) else
  let saved := graph.unlink v
  (runSavedStar saved.1 saved.2 tapes, degree)

/-- The degree allowance applies even on rejected or zero-degree stars. -/
theorem eliminate_degree_le (graph : IndexedPivotGraph n p q) (v : Fin n) (allowance : ℕ)
    (tapes : ℕ → List (BitVec b) × List (BitVec b)) :
    (graph.eliminate v allowance tapes).2 ≤ allowance := by
  by_cases exceeds : graph.rows[v].size > allowance
  · simp only [eliminate, ite_eq_left exceeds, Nat.zero_le]
  · simp only [eliminate, ite_eq_right exceeds]
    exact Nat.le_of_not_gt exceeds

/-- The finite inputs of one step. Distinct tape addresses are used
for the pivot, and for the two draws of each emitted edge. -/
structure StepWords (b : ℕ) where
  pivot : List (BitVec b)
  draws : ℕ → List (BitVec b) × List (BitVec b)

/-- Uniformly select an eligible pivot by its current position and
remove it by exchanging it with the last slot. No live graph suffix
or eligible suffix is copied. -/
def step (graph : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : StepWords b) :
    Option (IndexedPivotGraph n p q × Array (Fin n)) × ℕ :=
  match (boundedModuloDraw eligible.size words.pivot).1, eligible.back? with
  | some i, some last =>
    let v := eligible[i]
    let rest := (eligible.set i last).pop
    let (next, spent) := graph.eliminate v allowance words.draws
    (next.map fun out => (out, rest), spent)
  | _, _ => (none, 0)

/-- The live graph, eligible vertices and remaining degree allowance. -/
abbrev EliminationState (n p q : ℕ) :=
  Option (IndexedPivotGraph n p q × Array (Fin n)) × ℕ

/-- Advance the actual elimination state. Repeated positions in a
rejected execution use the failed state and consume no further draws. -/
def advance (words : StepWords b) : EliminationState n p q → EliminationState n p q
  | (none, remaining) => (none, remaining)
  | (some (current, live), remaining) =>
    let (next, spent) := current.step live remaining words
    (next, remaining - spent)

/-- Execute the requested partial elimination with a hard degree
allowance. It retains one fixed address space for the entire tape. -/
def run (graph : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b) : EliminationState n p q :=
  foldIndexed (α := fun _ => EliminationState n p q)
    (some (graph, eligible), allowance) (fun i => advance (words i))

/-- Observe the prefix of the same execution, with its original tape
addresses. A bound beyond the final step reports the final state. -/
noncomputable def runPrefix (graph : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b) (count : ℕ) :
    EliminationState n p q :=
  if within : count ≤ eligible.size then
    foldIndexedPrefix (α := fun _ => EliminationState n p q)
      (some (graph, eligible), allowance) (fun i => advance (words i)) count within
  else graph.run eligible allowance words

/-- The history's final prefix equals the output consumed by the
quantization and resampling stage. -/
theorem runPrefix_final (graph : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b) :
    graph.runPrefix eligible allowance words eligible.size = graph.run eligible allowance words := by
  simp only [runPrefix, dite_eq_left (Nat.le_refl _), run, foldIndexed]

/-- Before the tape ends, the next prefix uses its actual next word. -/
theorem runPrefix_succ (graph : IndexedPivotGraph n p q) (eligible : Array (Fin n))
    (allowance : ℕ) (words : Fin eligible.size → StepWords b)
    (i : ℕ) (hi : i < eligible.size) :
    graph.runPrefix eligible allowance words (i + 1) =
      advance (words ⟨i, hi⟩) (graph.runPrefix eligible allowance words i) := by
  simp only [runPrefix, dite_eq_left hi.le, dite_eq_left (Nat.succ_le_of_lt hi), foldIndexedPrefix]

/-- Quantize the realized remainder on the common binary grid.
Small values become zero and are dropped. An oversized left shift
signals failure before allocating a wide integer. -/
def quantize {w : ℕ} (graph : IndexedPivotGraph n p q) (grid : ℤ) :
    Option (Array (ConductanceEdge (Fin n) w)) :=
  graph.edges.foldlM (fun out (_, edge) => do
    let shift := edge.weight.exponent.toInt - grid
    let mantissa := edge.weight.mantissa.toNat
    let word ← if 0 ≤ shift then
      if shift.toNat < w then some (mantissa <<< shift.toNat) else none
    else
      let distance := (-shift).toNat
      some (if p < distance then 0 else mantissa >>> distance)
    if word = 0 then return out
    if word < 2 ^ w then return out.push ⟨edge.source, edge.target, BitVec.ofNat w word⟩
    none) #[]

/-- Importance weight in the original conductance grid. The denominator
uses the number of draws and the selected row's actual score. -/
def reweightOccurrence {w : ℕ} (edge : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) : Option (ConductanceEdge (Fin n) w) :=
  let numerator := edge.word.toNat * total / (draws * score)
  if score = 0 ∨ draws = 0 ∨ 2 ^ w ≤ numerator then none
  else some ⟨edge.source, edge.target, BitVec.ofNat w numerator⟩

/-- Every stored occurrence uses the exact truncated quotient, with no
wrapped numerator. This is the rounded weight for the actual draw law. -/
theorem reweightOccurrence_word {w : ℕ} (edge out : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) (selected : reweightOccurrence edge total score draws = some out) :
    out.word.toNat = edge.word.toNat * total / (draws * score) := by
  dsimp only [reweightOccurrence] at selected
  split at selected
  · contradiction
  · rename_i fits
    have bound : edge.word.toNat * total / (draws * score) < 2 ^ w := by omega
    cases selected
    exact Nat.mod_eq_of_lt bound

/-- With positive sample count and score, the word-width constraint
is exactly the remaining failure test. -/
theorem reweightOccurrence_some {w : ℕ} (edge : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) (hS : 0 < score) (hD : 0 < draws)
    (hWidth : edge.word.toNat * total / (draws * score) < 2 ^ w) :
    ∃ out, reweightOccurrence edge total score draws = some out := by
  simp only [reweightOccurrence, hS.ne', hD.ne', not_le_of_gt hWidth, or_self, ↓reduceIte, Option.some.injEq]
  exact ⟨_, rfl⟩

/-- Rounding an occurrence only changes its stored conductance. -/
theorem reweightOccurrence_endpoints {w : ℕ} (edge out : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) (selected : reweightOccurrence edge total score draws = some out) :
    out.source = edge.source ∧ out.target = edge.target := by
  dsimp only [reweightOccurrence] at selected
  split at selected
  · contradiction
  · cases selected
    exact ⟨rfl, rfl⟩

/-- The represented conductance loses less than one grid unit from
the importance weight. Failed draws have no represented conductance. -/
theorem reweightOccurrence_rounding {w : ℕ} (edge out : ConductanceEdge (Fin n) w)
    (total score draws : ℕ) (selected : reweightOccurrence edge total score draws = some out) :
    out.weight ≤ (edge.weight * (total : ℝ)) / ((draws : ℝ) * score) ∧
      (edge.weight * (total : ℝ)) / ((draws : ℝ) * score) < out.weight + 1 := by
  have word := reweightOccurrence_word edge out total score draws selected
  have positive : 0 < draws * score := by
    dsimp only [reweightOccurrence] at selected
    split at selected
    · contradiction
    · rename_i valid
      have hD : 0 < draws := by omega
      have hS : 0 < score := by omega
      exact Nat.mul_pos hD hS
  have positiveR : 0 < (draws : ℝ) * score := by exact_mod_cast positive
  have lower := Nat.div_mul_le_self (edge.word.toNat * total) (draws * score)
  have upper : edge.word.toNat * total <
      (edge.word.toNat * total / (draws * score) + 1) * (draws * score) :=
    (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  constructor
  · apply (le_div_iff₀ positiveR).mpr
    simp only [ConductanceEdge.weight, word]
    exact_mod_cast lower
  · apply (div_lt_iff₀ positiveR).mpr
    simp only [ConductanceEdge.weight, word]
    exact_mod_cast upper

/-- Build the occurrence sampler for the exact table of supplied scores. -/
def resampleSampler {m : ℕ} (scores : Vector ℕ m) : ScoreTree (Fin m) :=
  (ScoreTree.install scores (Nat.log2 m + 1)).1

/-- The occurrence ID from the same capped draw used in resampling. -/
def resampleIndex {m : ℕ} (sampler : ScoreTree (Fin m)) (tape : List (BitVec b)) :
    Option (Fin m) :=
  (drawScoreTree sampler tape).1.1

/-- Apply one actual tape and round the chosen occurrence. -/
def sampleOccurrence {w : ℕ} (edges : Array (ConductanceEdge (Fin n) w))
    (scores : Vector ℕ edges.size) (sampler : ScoreTree (Fin edges.size))
    (draws : ℕ) (tape : List (BitVec b)) : Option (ConductanceEdge (Fin n) w) := do
  let j ← resampleIndex sampler tape
  reweightOccurrence edges[j] sampler.total scores[j] draws

/-- Append the next rounded edge unless it has zero conductance. -/
def appendSample {w : ℕ} (out : Array (ConductanceEdge (Fin n) w))
    (next : Option (ConductanceEdge (Fin n) w)) : Option (Array (ConductanceEdge (Fin n) w)) := do
  let edge ← next
  return if edge.word.toNat = 0 then out else out.push edge

/-- Draw independently addressed finite tickets with replacement from
the quantized remainder. A rejection or an out-of-width importance
weight fails the invocation. The input scores come from the external
leverage estimator on this exact edge table. -/
def resample {w : ℕ} (edges : Array (ConductanceEdge (Fin n) w))
    (scores : Vector ℕ edges.size) (draws : ℕ)
    (tapes : Fin draws → List (BitVec b)) : Option (Array (ConductanceEdge (Fin n) w)) :=
  let sampler := resampleSampler scores
  Fin.foldl draws (fun state i => state.bind fun out =>
    appendSample out (sampleOccurrence edges scores sampler draws (tapes i))) (some (Array.mkEmpty draws))

/-- One complete graph invocation, from explicit copies through the
partial elimination and resparsification. Invoke the leverage
calculation on the array that will actually be sampled. -/
def reduce {w : ℕ} (edges : Array (PivotEdge n p q)) (eligible : Array (Fin n))
    (allowance : ℕ) (pivotWords : Fin eligible.size → StepWords b) (grid : ℤ)
    (leverage : (edgeTable : Array (ConductanceEdge (Fin n) w)) → Option (Vector ℕ edgeTable.size))
    (draws : ℕ) (sampleWords : Fin draws → List (BitVec b)) :
    Option (Array (ConductanceEdge (Fin n) w)) × ℕ :=
  let (state, remaining) := (build edges).run eligible allowance pivotWords
  let output := do
    let (remainder, _) ← state
    let quantized ← remainder.quantize grid
    let scores ← leverage quantized
    resample quantized scores draws sampleWords
  (output, allowance - remaining)

end IndexedPivotGraph
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

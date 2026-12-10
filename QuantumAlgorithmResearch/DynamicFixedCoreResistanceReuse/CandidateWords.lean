module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.BitVec
public import Init.Data.Vector.Lemmas

/-!

# Active candidate words
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- A candidate edge has two endpoint words and one weight word. -/
abbrev EdgeWords (w : ℕ) := BitVec w × BitVec w × BitVec w

/-- The immutable candidate table and mutable one-word activity cells. -/
structure CandidateWords (w k : ℕ) where
  table : Vector (EdgeWords w) k
  active : Vector Bool k

/-- The addressed operations performed by the activity scan and toggles. -/
inductive CandidateAccess (k : ℕ)
  | readActivity (i : Fin k)
  | writeActivity (i : Fin k) (value : Bool)
  | copyEdge (i : Fin k)

/-- Reading or writing an activity cell costs one access. Copying an edge into the active
edge buffer reads and writes its three constituent words. -/
def candidateWordAccesses {k : ℕ} : CandidateAccess k → ℕ
  | .readActivity _ | .writeActivity _ _ => 1
  | .copyEdge _ => 6

/-- Flip a candidate by reading and writing that specific activity cell. -/
def toggleCandidate {w k : ℕ} (cache : CandidateWords w k) (i : Fin k) :
    CandidateWords w k × List (CandidateAccess k) :=
  let value := !cache.active[i]
  ({cache with active := cache.active.set i value}, [.readActivity i, .writeActivity i value])

/-- Flipping updates just the specified cell and performs two word accesses. -/
theorem toggleCandidate_spec {w k : ℕ} (cache : CandidateWords w k) (i j : Fin k) :
    (toggleCandidate cache i).1.active[j] = (if j = i then !cache.active[j] else cache.active[j]) ∧
      ((toggleCandidate cache i).2.map candidateWordAccesses).sum = 2 := by
  constructor
  · by_cases h : j = i
    · subst j
      simp [toggleCandidate]
    · have hIndex : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
      simp [toggleCandidate, h, hIndex]
  · rfl

/-- A scan materializes exactly the active edges in table order, with the performed accesses. -/
def scanCandidates {w k : ℕ} (cache : CandidateWords w k) :
    List (Fin k) → List (EdgeWords w) × List (CandidateAccess k)
  | [] => ([], [])
  | i :: is =>
    if cache.active[i] then
      let edge := cache.table[i]
      let (edges, trace) := scanCandidates cache is
      (edge :: edges, .readActivity i :: .copyEdge i :: trace)
    else
      let (edges, trace) := scanCandidates cache is
      (edges, .readActivity i :: trace)

/-- The executed scan and its exact word-access count preserve parallel edge occurrences. -/
theorem scanCandidates_spec {w k : ℕ} (cache : CandidateWords w k) (is : List (Fin k)) :
    (scanCandidates cache is).1 = (is.filter fun i => cache.active[i]).map (fun i => cache.table[i]) ∧
      ((scanCandidates cache is).2.map candidateWordAccesses).sum =
        is.length + 6 * (scanCandidates cache is).1.length := by
  induction is with
  | nil => simp [scanCandidates]
  | cons i is ih =>
    cases ha : cache.active[i]
    · simp only [scanCandidates, ha, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        List.map_cons, List.sum_cons, List.length_cons, candidateWordAccesses]
      exact ⟨ih.1, by omega⟩
    · simp only [scanCandidates, ha, ↓reduceIte, List.filter_cons, List.map_cons, List.sum_cons,
        List.length_cons, candidateWordAccesses]
      exact ⟨congrArg (List.cons _) ih.1, by omega⟩

/-- Scanning the full finite table uses at most seven accesses per candidate. -/
theorem scanAllCandidates_accesses {w k : ℕ} (cache : CandidateWords w k) :
    ((scanCandidates cache (List.finRange k)).2.map candidateWordAccesses).sum ≤ 7 * k := by
  obtain ⟨hEdges, hCount⟩ := scanCandidates_spec cache (List.finRange k)
  rw [hCount, hEdges, List.length_map, List.length_finRange]
  have h := List.length_filter_le (fun i => cache.active[i]) (List.finRange k)
  rw [List.length_finRange] at h
  omega

/-- A hidden sequence selects flips by index and requests for the active candidate table. -/
inductive CandidateCommand (k : ℕ)
  | toggle (i : Fin k)
  | query

/-- The run retains the final table, every query output, and the accessed addresses. -/
structure CandidateRun (w k : ℕ) where
  cache : CandidateWords w k
  queriedEdges : List (List (EdgeWords w))
  accesses : List (CandidateAccess k)

/-- Execute the operations in order and make each query use the table after preceding flips. -/
def runCandidateProgram {w k : ℕ} (cache : CandidateWords w k) :
    List (CandidateCommand k) → CandidateRun w k
  | [] => ⟨cache, [], []⟩
  | .toggle i :: cmds =>
    let (next, trace) := toggleCandidate cache i
    let rest := runCandidateProgram next cmds
    {rest with accesses := trace ++ rest.accesses}
  | .query :: cmds =>
    let (edges, trace) := scanCandidates cache (List.finRange k)
    let rest := runCandidateProgram cache cmds
    {rest with queriedEdges := edges :: rest.queriedEdges, accesses := trace ++ rest.accesses}

/-- Counts of the two command kinds are derived from the supplied operation sequence. -/
def candidateIsQuery {k : ℕ} : CandidateCommand k → Bool
  | .toggle _ => false
  | .query => true

@[simp]
theorem candidateIsQuery_toggle {k : ℕ} (i : Fin k) :
    candidateIsQuery (.toggle i) = false := rfl

@[simp]
theorem candidateIsQuery_query {k : ℕ} :
    candidateIsQuery (.query : CandidateCommand k) = true := rfl

/-- The trace throughout the whole sequence uses two accesses per flip and at most seven
per candidate per query, uniformly over every initial table and activity mask. -/
theorem runCandidateProgram_accesses {w k : ℕ} (cache : CandidateWords w k)
    (cmds : List (CandidateCommand k)) :
    ((runCandidateProgram cache cmds).accesses.map candidateWordAccesses).sum ≤
      2 * (cmds.filter (fun c => !candidateIsQuery c)).length +
        7 * k * (cmds.filter candidateIsQuery).length := by
  induction cmds generalizing cache with
  | nil => simp [runCandidateProgram]
  | cons cmd cmds ih =>
    cases cmd with
    | toggle i =>
      simp [runCandidateProgram, Nat.mul_succ]
      have hFlip := (toggleCandidate_spec cache i i).2
      rw [hFlip]
      have h := ih (toggleCandidate cache i).1
      omega
    | query =>
      simp [runCandidateProgram, List.filter_cons, Nat.mul_succ]
      have hScan := scanAllCandidates_accesses cache
      have h := ih cache
      omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

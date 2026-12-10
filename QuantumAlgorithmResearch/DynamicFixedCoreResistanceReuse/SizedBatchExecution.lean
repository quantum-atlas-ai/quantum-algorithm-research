module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BatchHierarchy

/-!

# Traversals for the materialized batch hierarchy
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {A : Type}

/-- The stored cardinality is established by the input traversal or a split.
It is never recovered by an implicit scan before a split. -/
structure SizedBatch (A : Type) where
  rows : List A
  size : ℕ
  correctSize : rows.length = size

/-- Count incoming records during one traversal. The returned natural counts
exactly the nonempty cells inspected by this traversal. -/
def inspectBatch : (xs : List A) → { steps : ℕ // xs.length = steps }
  | [] => ⟨0, rfl⟩
  | _ :: xs =>
    let n := inspectBatch xs
    ⟨n.val + 1, congrArg (· + 1) n.property⟩

def SizedBatch.inspect (xs : List A) : SizedBatch A :=
  let n := inspectBatch xs
  ⟨xs, n.val, n.property⟩

/-- Make both halves with one traversal of the split prefix. The return
counter comes from the very same loop that visits and copies the rows. -/
def cutBatch : ℕ → List A → (List A × List A) × ℕ
  | 0, xs => (([], xs), 0)
  | _ + 1, [] => (([], []), 0)
  | k + 1, i :: is =>
    let ((left, right), visited) := cutBatch k is
    ((i :: left, right), visited + 1)

theorem cutBatch_spec (k : ℕ) (xs : List A) :
    cutBatch k xs = ((xs.take k, xs.drop k), min k xs.length) := by
  induction k generalizing xs with
  | zero => simp [cutBatch]
  | succ k ih =>
    cases xs with
    | nil => simp [cutBatch]
    | cons i is => simp [cutBatch, ih, Nat.succ_min_succ]

/-- The one split step returns its actual batches and the number of rows
visited and copied by `cutBatch`. A retained leaf shares its row list. -/
def SizedBatch.split (threshold : ℕ) (batch : SizedBatch A) : List (SizedBatch A) × ℕ :=
  if batch.size ≤ threshold then ([batch], 0)
  else
    let k := batch.size / 2
    let cut := cutBatch k batch.rows
    have hLeft : cut.1.1.length = k := by
      unfold cut
      rw [cutBatch_spec, List.length_take, batch.correctSize, Nat.min_eq_left (Nat.div_le_self _ _)]
    have hRight : cut.1.2.length = batch.size - k := by
      unfold cut
      rw [cutBatch_spec, List.length_drop, batch.correctSize]
    ([⟨cut.1.1, k, hLeft⟩, ⟨cut.1.2, batch.size - k, hRight⟩], cut.2)

theorem SizedBatch.split_spec (threshold : ℕ) (batch : SizedBatch A) :
    (batch.split threshold).1.map SizedBatch.rows = splitBatch threshold batch.rows ∧
      (batch.split threshold).2 ≤ batch.size := by
  by_cases h : batch.size ≤ threshold
  · simp [SizedBatch.split, h, splitBatch, batch.correctSize]
  · simp [SizedBatch.split, h, splitBatch, batch.correctSize, cutBatch_spec]

/-- Materialize the terminal placements and the charges in the same traversal.
Each step reads one endpoint record and writes its two terminal words. -/
def placeReferenceEndpoints {V : Type} : List (V × V) → List V × ℕ
  | [] => ([], 0)
  | pair :: rest =>
    let (tail, written) := placeReferenceEndpoints rest
    (pair.1 :: pair.2 :: tail, written + 2)

theorem placeReferenceEndpoints_spec {V : Type} (xs : List (V × V)) :
    placeReferenceEndpoints xs = (xs.flatMap (fun pair => [pair.1, pair.2]), 2 * xs.length) := by
  induction xs with
  | nil => rfl
  | cons pair rest ih => simp [placeReferenceEndpoints, ih, List.flatMap_cons, Nat.mul_succ]

/-- Copy the fixed core words in front of the placed endpoint words, counting
only the new cells which this loop actually allocates. -/
def copyCoreWords {V : Type} (suffix : List V) : List V → List V × ℕ
  | [] => (suffix, 0)
  | word :: rest =>
    let (tail, written) := copyCoreWords suffix rest
    (word :: tail, written + 1)

theorem copyCoreWords_spec {V : Type} (suffix core : List V) :
    copyCoreWords suffix core = (core ++ suffix, core.length) := by
  induction core with
  | nil => rfl
  | cons word rest ih => simp [copyCoreWords, ih]

def placeBatchTerminals {V : Type} (core : List V) (batch : SizedBatch (V × V)) : List V × ℕ :=
  let (endpoints, writtenRefs) := placeReferenceEndpoints batch.rows
  let (rows, writtenCore) := copyCoreWords endpoints core
  (rows, writtenRefs + writtenCore)

theorem placeBatchTerminals_spec {V : Type} (core : List V) (batch : SizedBatch (V × V)) :
    placeBatchTerminals core batch =
      (batchTerminalWords core batch.rows, (batchTerminalWords core batch.rows).length) := by
  simp only [placeBatchTerminals, placeReferenceEndpoints_spec, copyCoreWords_spec,
    batchTerminalWords_length]
  rw [Nat.add_comm]
  rfl

/-- Execute one hierarchy layer. The output retains the terminal allocations
and the next list of control cells. The returned part of the ledger is
calculated from the loops, without a second traversal over any row list. -/
def executeSizedLayer {V : Type} (core : List V) (threshold : ℕ) :
    List (SizedBatch (V × V)) → (List (List V) × List (SizedBatch (V × V))) × (ℕ × ℕ × ℕ)
  | [] => (([], []), 0, 0, 0)
  | batch :: batches =>
    let ((terminals, next), nodes, copied, written) := executeSizedLayer core threshold batches
    let (rows, words) := placeBatchTerminals core batch
    let (children, visit) := batch.split threshold
    ((rows :: terminals, children ++ next), nodes + 1, copied + visit, written + words)

theorem executeSizedLayer_spec {V : Type} (core : List V) (threshold : ℕ)
    (frontier : List (SizedBatch (V × V))) :
    let r := executeSizedLayer core threshold frontier
    r.1.1 = (frontier.map SizedBatch.rows).map (batchTerminalWords core) ∧
    r.1.2.map SizedBatch.rows = (frontier.map SizedBatch.rows).flatMap (splitBatch threshold) ∧
    r.2.1 = frontier.length ∧ r.2.2.1 ≤ (frontier.map SizedBatch.size).sum ∧
    r.2.2.2 = frontierTerminalWords core (frontier.map SizedBatch.rows) := by
  induction frontier with
  | nil => simp [executeSizedLayer, frontierTerminalWords]
  | cons batch batches ih =>
    obtain ⟨hMap, hCopy⟩ := SizedBatch.split_spec threshold batch
    obtain ⟨hTerms, hNext, hNodes, hRows, hWords⟩ := ih
    simp only [executeSizedLayer, placeBatchTerminals_spec, List.map_cons, List.map_append,
      List.flatMap_cons, List.length_cons, List.sum_cons, hTerms, hNext, hNodes, hMap, true_and]
    constructor
    · exact (Nat.add_le_add hRows hCopy).trans_eq (Nat.add_comm _ _)
    · rw [hWords]
      unfold frontierTerminalWords
      rw [List.map_cons, List.sum_cons]
      exact Nat.add_comm _ _

/-- Reuse each materialized frontier for the next layer. Both the results
and cumulative charges are composed from the evaluated layer runs. -/
def executeSizedHierarchy {V : Type} (core : List V) (threshold : ℕ) :
    ℕ → List (SizedBatch (V × V)) → List (List (List V)) × (ℕ × ℕ × ℕ)
  | 0, _ => ([], 0, 0, 0)
  | depth + 1, frontier =>
    let ((terminals, next), nodes, copied, written) := executeSizedLayer core threshold frontier
    let (tail, n, c, w) := executeSizedHierarchy core threshold depth next
    (terminals :: tail, nodes + n, copied + c, written + w)

/-- The operation-count model covers the exact frontier and terminal
traversals. A reference row can be copied at most once per layer. -/
theorem executeSizedHierarchy_spec {V : Type} (core : List V) (threshold depth : ℕ)
    (frontier : List (SizedBatch (V × V))) :
    let r := executeSizedHierarchy core threshold depth frontier
    r.2.2.1 ≤ depth * (frontier.map SizedBatch.rows).flatten.length ∧
      r.2.2.2 = r.1.flatten.flatten.length := by
  induction depth generalizing frontier with
  | zero => simp [executeSizedHierarchy]
  | succ d ih =>
    let layer := executeSizedLayer core threshold frontier
    have hLayer := executeSizedLayer_spec core threshold frontier
    change layer.1.1 = _ ∧ layer.1.2.map SizedBatch.rows = _ ∧ layer.2.1 = _ ∧
      layer.2.2.1 ≤ _ ∧ layer.2.2.2 = _ at hLayer
    have hSame : (layer.1.2.map SizedBatch.rows).flatten = (frontier.map SizedBatch.rows).flatten := by
      rw [hLayer.2.1]
      generalize frontier.map SizedBatch.rows = batches
      induction batches with
      | nil => rfl
      | cons _ _ ih' =>
        simp [List.flatMap_cons, List.flatten_append, splitBatch_flatten, ih']
    have hSize : (frontier.map SizedBatch.size).sum = (frontier.map SizedBatch.rows).flatten.length := by
      simp only [List.length_flatten, List.map_map, Function.comp_def, SizedBatch.correctSize]
    obtain ⟨hCopied, hWritten⟩ := ih layer.1.2
    constructor
    · change layer.2.2.1 + (executeSizedHierarchy core threshold d layer.1.2).2.2.1 ≤ _
      rw [hSame] at hCopied
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (hLayer.2.2.2.1.trans_eq hSize) hCopied).trans_eq (Nat.add_comm _ _)
    · change layer.2.2.2 + (executeSizedHierarchy core threshold d layer.1.2).2.2.2 =
        (layer.1.1 :: (executeSizedHierarchy core threshold d layer.1.2).1).flatten.flatten.length
      rw [hWritten, List.flatten_cons, List.flatten_append, List.length_append, hLayer.2.2.2.2, hLayer.1]
      unfold frontierTerminalWords
      simp only [List.length_flatten, List.map_map, Function.comp_def]

/-- Layer charges are bounded before the actual batches or terminal IDs are
selected. The first count is for control cells, the second for copied rows,
and the third for written terminal words. -/
theorem executeSizedHierarchy_bounds {V : Type} (core : List V) (threshold depth : ℕ)
    (frontier : List (SizedBatch (V × V))) (hCore : core.length ≤ 2 * threshold)
    (hBatch : ∀ batch ∈ frontier.map SizedBatch.rows, threshold ≤ 2 * batch.length) :
    let N := (frontier.map SizedBatch.rows).flatten.length
    let r := executeSizedHierarchy core threshold depth frontier
    threshold * r.2.1 ≤ depth * (2 * N) ∧ r.2.2.1 ≤ depth * N ∧ r.2.2.2 ≤ depth * (6 * N) := by
  have hAccess {frontier : List (List (V × V))}
      (h : ∀ batch ∈ frontier, threshold ≤ 2 * batch.length) :
      threshold * frontier.length ≤ 2 * frontier.flatten.length ∧
        frontierTerminalWords core frontier ≤ 6 * frontier.flatten.length := by
    induction frontier with
    | nil => simp [frontierTerminalWords]
    | cons batch rest ih =>
      have hHead := h batch (List.mem_cons_self ..)
      obtain ⟨hCount, hWrites⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hWords := batchTerminalWords_length core batch
      simp only [List.length_cons, List.flatten_cons, List.length_append, Nat.mul_succ]
      constructor
      · omega
      · change (batchTerminalWords core batch).length + frontierTerminalWords core rest ≤ _
        omega
  have hChild (xs : List (V × V)) (h : threshold ≤ 2 * xs.length)
      (batch : List (V × V)) (hb : batch ∈ splitBatch threshold xs) : threshold ≤ 2 * batch.length := by
    apply frontier_batch_lower (d := 1) h
    change batch ∈ (splitBatch threshold xs).flatMap (fun ys => [ys])
    exact List.mem_flatMap.mpr ⟨batch, hb, List.mem_cons_self ..⟩
  suffices hBoth :
      threshold * (executeSizedHierarchy core threshold depth frontier).2.1 ≤
        depth * (2 * (frontier.map SizedBatch.rows).flatten.length) ∧
      (executeSizedHierarchy core threshold depth frontier).2.2.2 ≤
        depth * (6 * (frontier.map SizedBatch.rows).flatten.length) by
    exact ⟨hBoth.1, (executeSizedHierarchy_spec core threshold depth frontier).1, hBoth.2⟩
  induction depth generalizing frontier with
    | zero => simp [executeSizedHierarchy]
    | succ depth ih =>
      let view := frontier.map SizedBatch.rows
      let layer := executeSizedLayer core threshold frontier
      have hLayer : layer.1.2.map SizedBatch.rows = view.flatMap (splitBatch threshold) :=
        (executeSizedLayer_spec core threshold frontier).2.1
      have hFlatten (xs : List (List (V × V))) : (xs.flatMap (splitBatch threshold)).flatten = xs.flatten := by
        induction xs with
        | nil => rfl
        | cons batch xs ih0 =>
          simp [List.flatMap_cons, List.flatten_append, splitBatch_flatten, ih0]
      have hSame : (layer.1.2.map SizedBatch.rows).flatten = view.flatten := by rw [hLayer, hFlatten]
      have hNext (batch : List (V × V)) (hb : batch ∈ layer.1.2.map SizedBatch.rows) :
          threshold ≤ 2 * batch.length := by
        rw [hLayer] at hb
        obtain ⟨parent, hp, hc⟩ := List.mem_flatMap.mp hb
        exact hChild parent (hBatch parent hp) batch hc
      obtain ⟨hRecNodes, hRecWords⟩ := ih layer.1.2 hNext
      have hCount : layer.2.1 = view.length :=
        (executeSizedLayer_spec core threshold frontier).2.2.1.trans (List.length_map _).symm
      have hWritten : layer.2.2.2 = frontierTerminalWords core view :=
        (executeSizedLayer_spec core threshold frontier).2.2.2.2
      rw [hSame] at hRecNodes hRecWords
      constructor
      · change threshold * (layer.2.1 + (executeSizedHierarchy core threshold depth layer.1.2).2.1) ≤ _
        rw [Nat.mul_add, Nat.succ_mul, hCount]
        exact (Nat.add_le_add (hAccess hBatch).1 hRecNodes).trans_eq (Nat.add_comm _ _)
      · change layer.2.2.2 + (executeSizedHierarchy core threshold depth layer.1.2).2.2.2 ≤ _
        rw [Nat.succ_mul, hWritten]
        exact (Nat.add_le_add (hAccess hBatch).2 hRecWords).trans_eq (Nat.add_comm _ _)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

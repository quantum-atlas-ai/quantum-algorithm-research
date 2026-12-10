module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Balanced reference batches and their terminal storage

-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {A V : Type}

/-- A batch below the leaf threshold stays intact. A larger batch is bisected by position
in the reference list, so duplicate requests retain their multiplicity. -/
def splitBatch (k : ℕ) (xs : List A) : List (List A) :=
  if xs.length ≤ k then [xs] else
    [xs.take (xs.length / 2), xs.drop (xs.length / 2)]

/-- Expand the actual batch lists to a fixed depth. Carrying forward early leaves bounds
the storage even if a layer retains those leaves. -/
def batchFrontier (k : ℕ) : ℕ → List A → List (List A)
  | 0, xs => [xs]
  | d + 1, xs => (splitBatch k xs).flatMap (batchFrontier k d)

/-- The two halves reconstruct the input in order. -/
theorem splitBatch_flatten (k : ℕ) (xs : List A) : (splitBatch k xs).flatten = xs := by
  unfold splitBatch
  split <;> simp [List.take_append_drop]

/-- A depth-first scan of a layer visits each original request with its original multiplicity. -/
theorem batchFrontier_flatten (k d : ℕ) (xs : List A) : (batchFrontier k d xs).flatten = xs := by
  induction d generalizing xs with
  | zero => simp [batchFrontier]
  | succ d ih =>
    have h (rs : List (List A)) : (rs.flatMap (batchFrontier k d)).flatten = rs.flatten := by
      induction rs with
      | nil => rfl
      | cons r rs ihr => simp [List.flatMap_cons, List.flatten_append, ih, ihr]
    change ((splitBatch k xs).flatMap (batchFrontier k d)).flatten = xs
    rw [h, splitBatch_flatten]

/-- If a parent has at least half a full batch, every group produced by splitting it
also has at least half a full batch. -/
private theorem splitBatch_lower {k : ℕ} {xs : List A} (h : k ≤ 2 * xs.length)
    {t : List A} (ht : t ∈ splitBatch k xs) : k ≤ 2 * t.length := by
  unfold splitBatch at ht
  split at ht
  · simpa only [List.mem_singleton.mp ht] using h
  · rename_i hLarge
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    · rw [List.length_drop]
      omega

/-- At every layer above the leaf threshold, the nominal terminal overhead is charged to
at least half a batch of reference records per node. -/
theorem frontier_batch_lower {k d : ℕ} {xs : List A} (h : k ≤ 2 * xs.length)
    {t : List A} (ht : t ∈ batchFrontier k d xs) : k ≤ 2 * t.length := by
  induction d generalizing xs with
  | zero =>
    change t ∈ [xs] at ht
    simpa only [List.mem_singleton.mp ht] using h
  | succ d ih =>
    change t ∈ (splitBatch k xs).flatMap (batchFrontier k d) at ht
    obtain ⟨r, hr, hrt⟩ := List.mem_flatMap.mp ht
    exact ih (splitBatch_lower h hr) hrt

/-- If a layer has one factor of two in capacity for each split still to do, all its
terminal batches fit the leaf threshold. -/
theorem frontier_leaf_bound {k d : ℕ} {xs : List A} (h : xs.length ≤ k * 2 ^ d)
    {t : List A} (ht : t ∈ batchFrontier k d xs) : t.length ≤ k := by
  induction d generalizing xs with
  | zero =>
    change t ∈ [xs] at ht
    simpa only [List.mem_singleton.mp ht, pow_zero, mul_one] using h
  | succ d ih =>
    change t ∈ (splitBatch k xs).flatMap (batchFrontier k d) at ht
    obtain ⟨r, hr, hrt⟩ := List.mem_flatMap.mp ht
    have he : xs.length ≤ 2 * (k * 2 ^ d) := by
      rwa [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2] at h
    apply ih _ hrt
    unfold splitBatch at hr
    split at hr
    · rename_i hs
      rw [List.mem_singleton.mp hr]
      exact hs.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · rw [List.length_take, Nat.min_eq_left (by omega)]
        omega
      · rw [List.length_drop]
        omega

/-- Store the terminal IDs and both reference endpoints in every actual batch. This list
counts repeated IDs before optional deduplication. -/
def batchTerminalWords (K : List V) (xs : List (V × V)) : List V :=
  K ++ xs.flatMap (fun p => [p.1, p.2])

/-- Each request contributes two stored endpoint words. -/
theorem batchTerminalWords_length (K : List V) (xs : List (V × V)) :
    (batchTerminalWords K xs).length = K.length + 2 * xs.length := by
  induction xs with
  | nil => simp [batchTerminalWords]
  | cons p xs ih =>
    simp only [batchTerminalWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The word count traverses the materialized lists of every batch in the layer. -/
def frontierTerminalWords (K : List V) (batches : List (List (V × V))) : ℕ :=
  (batches.map fun xs => (batchTerminalWords K xs).length).sum

/-- Every layer reached from a root of at least half a batch uses at most six words per
original reference record, when at most two terminals arise per candidate edge. -/
theorem frontierTerminalWords_le (K : List V) (xs : List (V × V)) (k d : ℕ)
    (hK : K.length ≤ 2 * k) (hx : k ≤ 2 * xs.length) :
    frontierTerminalWords K (batchFrontier k d xs) ≤ 6 * xs.length := by
  have hEach (r : List (V × V)) (hr : r ∈ batchFrontier k d xs) :
      (batchTerminalWords K r).length ≤ 6 * r.length := by
    rw [batchTerminalWords_length]
    have h := frontier_batch_lower hx hr
    omega
  unfold frontierTerminalWords
  have hSum (bs : List (List (V × V)))
      (hb : ∀ r ∈ bs, (batchTerminalWords K r).length ≤ 6 * r.length) :
      (bs.map fun r => (batchTerminalWords K r).length).sum ≤ 6 * bs.flatten.length := by
    induction bs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      have h := hb r (List.mem_cons_self ..)
      have h' := ih (fun u hu => hb u (List.mem_cons_of_mem r hu))
      omega
  exact (hSum _ hEach).trans_eq (by rw [batchFrontier_flatten])

/-- Depth sufficient to reach a leaf from every nonempty split, even with leaf size one. -/
def batchDepth (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- Every terminal group at the computed depth fits the positive leaf threshold. -/
theorem frontier_leaf_at_depth {k : ℕ} (hk : 0 < k) {xs : List A}
    {batch : List A} (hb : batch ∈ batchFrontier k (batchDepth xs.length) xs) :
    batch.length ≤ k := by
  apply frontier_leaf_bound _ hb
  have h := Nat.lt_pow_succ_log_self (b := 2) Nat.one_lt_two xs.length
  exact h.le.trans (Nat.le_mul_of_pos_left _ hk)

/-- Materializing a hierarchy gives the actual terminal lists, including duplicate endpoints.
The types of these lists can be instantiated by the finite words on the target machine. -/
def terminalHierarchy (K : List V) (k : ℕ) (xs : List (V × V)) : List (List (List V)) :=
  (List.range (batchDepth xs.length + 1)).map
    (fun depth => (batchFrontier k depth xs).map (batchTerminalWords K))

/-- Counting all words in the materialized hierarchy charges each reference occurrence once
per depth and includes the core terminal list at each group. -/
theorem terminalHierarchy_storage (K : List V) (k : ℕ) (xs : List (V × V))
    (hK : K.length ≤ 2 * k) (hx : k ≤ 2 * xs.length) :
    ((terminalHierarchy K k xs).flatten.flatten).length ≤
      6 * xs.length * (batchDepth xs.length + 1) := by
  have hSum (ds : List ℕ) :
      (((ds.map (fun depth => (batchFrontier k depth xs).map
        (batchTerminalWords K))).flatten).flatten).length ≤ 6 * xs.length * ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatten_append, List.length_append,
        List.length_cons]
      have hLayer :
          ((batchFrontier k d xs).map (batchTerminalWords K)).flatten.length =
            frontierTerminalWords K (batchFrontier k d xs) := by
        unfold frontierTerminalWords
        simp only [List.length_flatten, List.map_map, Function.comp_def]
      rw [hLayer, Nat.mul_succ]
      exact (Nat.add_le_add (frontierTerminalWords_le K xs k d hK hx) ih).trans_eq (Nat.add_comm _ _)
  unfold terminalHierarchy
  simpa only [List.length_range] using hSum (List.range (batchDepth xs.length + 1))

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

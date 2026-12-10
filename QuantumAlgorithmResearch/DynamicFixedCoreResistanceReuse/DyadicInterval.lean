module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BlockCycleExecution

/-!

# An executable decomposition of an addressed interval
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- Position of a leaf in forward or reverse order. -/
def leafOffset (rev : Bool) : {h : ℕ} → BlockLeaf h → ℕ
  | 0, _ => 0
  | h + 1, a => (if a 0 = rev then 0 else 2 ^ h) + leafOffset rev (fun i => a i.succ)

/-- Every leaf is within the materialized address space. -/
theorem leafOffset_lt (rev : Bool) {h : ℕ} (a : BlockLeaf h) : leafOffset rev a < 2 ^ h := by
  induction h with
  | zero => simp [leafOffset]
  | succ h ih =>
    rw [leafOffset, pow_succ]
    split <;> have := ih (fun i => a i.succ) <;> omega

private theorem leafOffset_left {h : ℕ} (a : BlockLeaf (h + 1)) (h0 : a 0 = false) :
    leafOffset false a = leafOffset false (fun i => a i.succ) := by simp [leafOffset, h0]

private theorem leafOffset_right {h : ℕ} (a : BlockLeaf (h + 1)) (h0 : a 0 = true) :
    leafOffset false a = 2 ^ h + leafOffset false (fun i => a i.succ) := by simp [leafOffset, h0]

/-- A leaf and its reverse position sum to one less than the capacity. -/
theorem leafOffset_reverse {h : ℕ} (a : BlockLeaf h) :
    leafOffset false a + leafOffset true a + 1 = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hh := ih (fun i => a i.succ)
    cases ha : a 0 <;> simp only [leafOffset, ha, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, zero_add, pow_succ] <;> omega

/-- Lift addresses into an ambient child and prepend them to the output.
The auxiliary count is obtained by visiting the very same address list. -/
def liftCover {h j : ℕ} (up : BlockAddress h → BlockAddress j) (tail : List (BlockAddress j)) :
    List (BlockAddress h) → List (BlockAddress j) × ℕ
  | [] => (tail, 0)
  | b :: bs =>
    let (rest, visits) := liftCover up tail bs
    (up b :: rest, visits + 1)

/-- The lift traverses the input once and preserves its order. -/
theorem liftCover_spec {h j : ℕ} (up : BlockAddress h → BlockAddress j)
    (tail : List (BlockAddress j)) (bs : List (BlockAddress h)) :
    liftCover up tail bs = (bs.map up ++ tail, bs.length) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [liftCover, ih]

/-- Count the number of covering blocks at one leaf in the mathematical
specification. This function is absent from the decomposition's loop. -/
def coveredCount {h : ℕ} (a : BlockLeaf h) (bs : List (BlockAddress h)) : ℕ :=
  (bs.map fun b => if b.includes a then 1 else 0).sum

private theorem coveredCount_append {h : ℕ} (a : BlockLeaf h) (u v : List (BlockAddress h)) :
    coveredCount a (u ++ v) = coveredCount a u + coveredCount a v := by
  simp only [coveredCount, List.map_append, List.sum_append]

private theorem coveredCount_left {h : ℕ} (a : BlockLeaf (h + 1)) (bs : List (BlockAddress h)) :
    coveredCount a (bs.map BlockAddress.left) =
      if a 0 then 0 else coveredCount (fun i => a i.succ) bs := by
  cases ha : a 0 <;>
    simp [coveredCount, List.map_map, Function.comp_def, BlockAddress.includes, ha]

private theorem coveredCount_right {h : ℕ} (a : BlockLeaf (h + 1)) (bs : List (BlockAddress h)) :
    coveredCount a (bs.map BlockAddress.right) =
      if a 0 then coveredCount (fun i => a i.succ) bs else 0 := by
  cases ha : a 0 <;>
    simp [coveredCount, List.map_map, Function.comp_def, BlockAddress.includes, ha]

/-- Take a prefix in either leaf order, visiting only one child on a
partial step. The returned count charges the recursive visits and lifts. -/
def dyadicEndCover (rev : Bool) : (h : ℕ) → ℕ → List (BlockAddress h) × ℕ
  | 0, size => (if size = 0 then [] else [.root], 1)
  | h + 1, size =>
    if size = 0 then ([], 1) else if 2 ^ (h + 1) ≤ size then ([.root], 1) else
      let first := if rev then BlockAddress.right else BlockAddress.left
      let last := if rev then BlockAddress.left else BlockAddress.right
      if size ≤ 2 ^ h then
        let (bs, reads) := dyadicEndCover rev h size
        let (out, copies) := liftCover first [] bs
        (out, reads + copies + 1)
      else
        let (bs, reads) := dyadicEndCover rev h (size - 2 ^ h)
        let (out, copies) := liftCover last [] bs
        (first .root :: out, reads + copies + 1)

/-- The program partitions the chosen prefix, including when the requested
size exceeds the address space. Both the output and the charged traversals
have height-only bounds. -/
theorem dyadicEndCover_spec (rev : Bool) (h size : ℕ) :
    (∀ a : BlockLeaf h, coveredCount a (dyadicEndCover rev h size).1 =
      if leafOffset rev a < size then 1 else 0) ∧
    (dyadicEndCover rev h size).1.length ≤ h + 1 ∧
    (dyadicEndCover rev h size).2 ≤ (h + 1) ^ 2 := by
  induction h generalizing size with
  | zero =>
    by_cases hs : size = 0
    · simp [hs, dyadicEndCover, coveredCount, leafOffset]
    · have hPos := Nat.pos_of_ne_zero hs
      simp [hs, dyadicEndCover, coveredCount, leafOffset, BlockAddress.includes, hPos]
  | succ h ih =>
    by_cases hz : size = 0
    · simp [hz, dyadicEndCover, coveredCount]
      simpa only [one_pow] using Nat.pow_le_pow_left (by omega : 1 ≤ h + 1 + 1) 2
    by_cases hAll : 2 ^ (h + 1) ≤ size
    · have ha (a : BlockLeaf (h + 1)) := (leafOffset_lt rev a).trans_le hAll
      simp [dyadicEndCover, hz, hAll, coveredCount, BlockAddress.includes, ha]
      simpa only [one_pow] using Nat.pow_le_pow_left (by omega : 1 ≤ h + 1 + 1) 2
    by_cases hh : size ≤ 2 ^ h
    · obtain ⟨hCover, hCount, hVisits⟩ := ih size
      have hc (a : BlockLeaf (h + 1)) :
          coveredCount a (((dyadicEndCover rev h size).1).map
            (if rev then BlockAddress.right else BlockAddress.left)) =
            if leafOffset rev a < size then 1 else 0 := by
        have hx := hCover (fun i => a i.succ)
        cases rev <;> cases ha : a 0 <;>
          simp only [ha, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, coveredCount_left,
            coveredCount_right, leafOffset, zero_add, hx] <;> split <;> omega
      simp only [dyadicEndCover, hz, hAll, hh, ↓reduceIte, liftCover_spec, List.append_nil, List.length_map]
      exact ⟨hc, hCount.trans (Nat.le_succ _), by nlinarith⟩
    · obtain ⟨hCover, hCount, hVisits⟩ := ih (size - 2 ^ h)
      have hc (a : BlockLeaf (h + 1)) :
          coveredCount a ((if rev then BlockAddress.right else BlockAddress.left) .root ::
              ((dyadicEndCover rev h (size - 2 ^ h)).1).map
                (if rev then BlockAddress.left else BlockAddress.right)) =
            if leafOffset rev a < size then 1 else 0 := by
        have hx := hCover (fun i => a i.succ)
        have hl := leafOffset_lt rev (fun i => a i.succ)
        rw [show coveredCount a (_ :: _) = (if (if rev then BlockAddress.right else BlockAddress.left)
            (.root : BlockAddress h) |>.includes a then 1 else 0) + coveredCount a _
          from rfl]
        cases rev <;> cases ha : a 0 <;>
          simp only [ha, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, BlockAddress.includes,
            Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, coveredCount_left, coveredCount_right,
            leafOffset, add_zero, zero_add, hx] <;> split <;> (try split) <;> omega
      simp only [dyadicEndCover, hz, hAll, hh, ↓reduceIte, liftCover_spec, List.append_nil, List.length_cons,
        List.length_map]
      exact ⟨hc, Nat.succ_le_succ hCount, by nlinarith⟩

/-- Decompose a forward half-open interval. On the first split that
straddles both children, the two boundary fragments use end covers. -/
def dyadicIntervalCover : (h : ℕ) → ℕ → ℕ → List (BlockAddress h) × ℕ
  | 0, lo, hi => (if lo = 0 ∧ 0 < hi then [.root] else [], 1)
  | h + 1, lo, hi =>
    if hi ≤ lo then ([], 1) else if hi ≤ 2 ^ h then
      let (bs, reads) := dyadicIntervalCover h lo hi
      let (out, copies) := liftCover BlockAddress.left [] bs
      (out, reads + copies + 1)
    else if 2 ^ h ≤ lo then
      let (bs, reads) := dyadicIntervalCover h (lo - 2 ^ h) (hi - 2 ^ h)
      let (out, copies) := liftCover BlockAddress.right [] bs
      (out, reads + copies + 1)
    else
      let (ls, leftReads) := dyadicEndCover true h (2 ^ h - lo)
      let (rs, rightReads) := dyadicEndCover false h (hi - 2 ^ h)
      let (right, rightCopies) := liftCover BlockAddress.right [] rs
      let (both, leftCopies) := liftCover BlockAddress.left right ls
      (both, leftReads + rightReads + leftCopies + rightCopies + 1)

/-- The emitted block addresses partition the interval exactly, with
at most two block addresses per level and a quadratic height charge. -/
theorem dyadicIntervalCover_spec (h lo hi : ℕ) :
    (∀ a : BlockLeaf h, coveredCount a (dyadicIntervalCover h lo hi).1 =
      if lo ≤ leafOffset false a ∧ leafOffset false a < hi then 1 else 0) ∧
    (dyadicIntervalCover h lo hi).1.length ≤ 2 * (h + 1) ∧
    (dyadicIntervalCover h lo hi).2 ≤ 2 * (h + 1) ^ 2 := by
  induction h generalizing lo hi with
  | zero =>
    by_cases h : lo = 0 ∧ 0 < hi <;> simp [dyadicIntervalCover, h, leafOffset, coveredCount,
      BlockAddress.includes]
  | succ h ih =>
    by_cases he : hi ≤ lo
    · have hf (a : BlockLeaf (h + 1)) : ¬(lo ≤ leafOffset false a ∧ leafOffset false a < hi) := by omega
      simp [dyadicIntervalCover, he, hf, coveredCount]
      have hPow : 1 ≤ (h + 1 + 1) ^ 2 := by
        simpa only [one_pow] using Nat.pow_le_pow_left (by omega : 1 ≤ h + 1 + 1) 2
      omega
    by_cases hLeft : hi ≤ 2 ^ h
    · obtain ⟨hCover, hCount, hVisits⟩ := ih lo hi
      simp only [dyadicIntervalCover, he, hLeft, ↓reduceIte, liftCover_spec, List.append_nil, List.length_map,
        coveredCount_left]
      refine ⟨?_, by omega, by nlinarith⟩
      intro a
      have hx := hCover (fun i => a i.succ)
      cases ha : a 0
      · simp only [Bool.false_eq_true, ↓reduceIte, hx, leafOffset_left a ha]
      · simp only [↓reduceIte, leafOffset_right a ha]
        split <;> omega
    by_cases hRight : 2 ^ h ≤ lo
    · obtain ⟨hCover, hCount, hVisits⟩ := ih (lo - 2 ^ h) (hi - 2 ^ h)
      simp only [dyadicIntervalCover, he, hLeft, hRight, ↓reduceIte, liftCover_spec, List.append_nil,
        List.length_map, coveredCount_right]
      refine ⟨?_, by omega, by nlinarith⟩
      intro a
      have hx := hCover (fun i => a i.succ)
      have hb := leafOffset_lt false (fun i => a i.succ)
      cases ha : a 0
      · simp only [Bool.false_eq_true, ↓reduceIte, leafOffset_left a ha]
        split <;> omega
      · simp only [↓reduceIte, hx, leafOffset_right a ha]
        split <;> split <;> omega
    · obtain ⟨hLCover, hLCount, hLVisits⟩ := dyadicEndCover_spec true h (2 ^ h - lo)
      obtain ⟨hRCover, hRCount, hRVisits⟩ := dyadicEndCover_spec false h (hi - 2 ^ h)
      simp only [dyadicIntervalCover, he, hLeft, hRight, ↓reduceIte, liftCover_spec, List.append_nil,
        List.length_map, List.length_append, coveredCount_append, coveredCount_left, coveredCount_right]
      refine ⟨?_, by omega, by nlinarith⟩
      intro a
      have hx := hLCover (fun i => a i.succ)
      have hy := hRCover (fun i => a i.succ)
      have hb := leafOffset_lt false (fun i => a i.succ)
      have hr := leafOffset_reverse (fun i => a i.succ)
      cases ha : a 0
      · simp only [Bool.false_eq_true, ↓reduceIte, leafOffset_left a ha, add_zero, hx]
        split <;> split <;> omega
      · simp only [↓reduceIte, leafOffset_right a ha, zero_add, hy]
        split <;> split <;> omega

/-- The interval compiles directly to a signed contribution to a cycle. -/
def signedIntervalBlocks (h lo hi : ℕ) (sign : ℤ) : List (BlockAddress h × ℤ) :=
  (dyadicIntervalCover h lo hi).1.map (fun b => (b, sign))

/-- The generated blocks realize exactly their dense signed direction. -/
theorem signedIntervalBlocks_direction (h lo hi : ℕ) (sign : ℤ) (a : BlockLeaf h) :
    WeightedBlockTree.blockDirection (signedIntervalBlocks h lo hi sign) a =
      if lo ≤ leafOffset false a ∧ leafOffset false a < hi then sign else 0 := by
  have hSum (bs : List (BlockAddress h)) :
      WeightedBlockTree.blockDirection (bs.map (fun b => (b, sign))) a =
        (coveredCount a bs : ℤ) * sign := by
    induction bs with
    | nil => simp [WeightedBlockTree.blockDirection, coveredCount]
    | cons b bs ih =>
      change (if b.includes a then sign else 0) +
        WeightedBlockTree.blockDirection (bs.map (fun v => (v, sign))) a =
        ((if b.includes a then (1 : ℕ) else 0) + coveredCount a bs : ℕ) * sign
      rw [ih, Nat.cast_add]
      cases b.includes a <;> simp [add_mul]
  rw [signedIntervalBlocks, hSum, (dyadicIntervalCover_spec h lo hi).1 a]
  split <;> simp

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

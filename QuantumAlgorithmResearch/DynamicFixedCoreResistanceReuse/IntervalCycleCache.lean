module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.DyadicInterval

/-!

# Install the cycle cache from signed intervals
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- One signed interval of a path in the tree layout. -/
structure SignedInterval where
  lo : ℕ
  hi : ℕ
  sign : ℤ

def SignedInterval.hits (s : SignedInterval) (i : ℕ) : Prop := s.lo ≤ i ∧ i < s.hi

instance (s : SignedInterval) (i : ℕ) : Decidable (s.hits i) :=
  inferInstanceAs (Decidable (s.lo ≤ i ∧ i < s.hi))

def intervalDirection (path : List SignedInterval) (i : ℕ) : ℤ :=
  (path.map fun s => if s.hits i then s.sign else 0).sum

/-- The stored operands of one integer cycle correction. -/
structure CachedBlockCycle (h : ℕ) where
  blocks : List (BlockAddress h × ℤ)
  denominator : ℤ

/-- Install the signed addresses of a single interval ahead of the tail. -/
def cacheAddresses {h : ℕ} (T : WeightedBlockTree h) (s : ℤ) :
    List (BlockAddress h) → CachedBlockCycle h → CachedBlockCycle h × ℕ
  | [], tail => (tail, 0)
  | b :: bs, tail =>
    let (rest, n) := cacheAddresses T s bs tail
    let ((weight, _), visits) := WeightedBlockTree.readBlock b T
    (⟨(b, s) :: rest.blocks, (weight : ℤ) * s ^ 2 + rest.denominator⟩, n + visits + 1)

private theorem cacheAddresses_spec {h : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (s : ℤ) (bs : List (BlockAddress h)) (tail : CachedBlockCycle h) :
    let out := cacheAddresses T s bs tail
    out.1.blocks = bs.map (fun b => (b, s)) ++ tail.blocks ∧
      out.1.denominator = tail.denominator +
        ∑ a : BlockLeaf h, ((T.cellAt a).1 : ℤ) * coveredCount a bs * s ^ 2 ∧
      out.2 ≤ (h + 2) * bs.length := by
  induction bs with
  | nil => simp [cacheAddresses, coveredCount]
  | cons b bs ih =>
    rcases ih with ⟨hBlocks, hDen, hCount⟩
    refine ⟨congrArg ((b, s) :: ·) hBlocks, ?_, ?_⟩
    · change ((T.readBlock b).1.1 : ℤ) * s ^ 2 + (cacheAddresses T s bs tail).1.denominator = _
      rw [hDen, (T.readBlock_at b hT).1, Nat.cast_sum, sum_mul]
      have hSplit (a : BlockLeaf h) :
          (((T.cellAt a).1 : ℤ) * coveredCount a (b :: bs) * s ^ 2) =
          (if b.includes a then ((T.cellAt a).1 : ℤ) else 0) * s ^ 2 +
            ((T.cellAt a).1 : ℤ) * coveredCount a bs * s ^ 2 := by
        change (↑(T.cellAt a).1 : ℤ) * ((if b.includes a then (1 : ℕ) else 0) + coveredCount a bs) *
          s ^ 2 = _
        cases b.includes a <;> push_cast <;> simp
        ring
      simp only [hSplit, sum_add_distrib, Nat.cast_ite, Nat.cast_zero]
      abel
    · change (cacheAddresses T s bs tail).2 + (T.readBlock b).2 + 1 ≤ _
      have hv := (T.block_visits b 0).1.trans_le (Nat.succ_le_succ b.depth_le)
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Compile and install the stored block addresses and weighted square
norm in one pass over the signed intervals. Each address is visited to
read its aggregate weight. The returned count includes the compiler
visits, addressed reads and emitted records. -/
def cacheIntervalCycle {h : ℕ} (T : WeightedBlockTree h) :
    List SignedInterval → CachedBlockCycle h × ℕ
  | [] => (⟨[], 0⟩, 0)
  | s :: ss =>
    let (tail, remaining) := cacheIntervalCycle T ss
    let (addresses, splits) := dyadicIntervalCover h s.lo s.hi
    let (installed, reads) := cacheAddresses T s.sign addresses tail
    (installed, remaining + splits + reads + 1)

private theorem blockDirection_append {h : ℕ} (a : BlockLeaf h) (u v : List (BlockAddress h × ℤ)) :
    WeightedBlockTree.blockDirection (u ++ v) a =
    WeightedBlockTree.blockDirection u a + WeightedBlockTree.blockDirection v a := by
  simp only [WeightedBlockTree.blockDirection, List.map_append, List.sum_append]

private theorem intervalDirection_miss (i : ℕ) (path : List SignedInterval)
    (hMiss : ∀ s ∈ path, ¬s.hits i) : intervalDirection path i = 0 := by
  induction path with
  | nil => rfl
  | cons s ss ih =>
    have hs := hMiss s (List.mem_cons_self)
    have hTail := ih fun t ht => hMiss t (List.mem_cons_of_mem _ ht)
    change (if s.hits i then s.sign else 0) + intervalDirection ss i = 0
    rw [ite_eq_right hs, hTail, add_zero]

/-- The installed norm and directions are the actual integer solver's
operands. The disjointness condition is stated on the input intervals.
The cost and space bounds are uniform over the materialized tree data. -/
theorem cacheIntervalCycle_spec {h : ℕ} (T : WeightedBlockTree h) (hT : T.consistent)
    (path : List SignedInterval)
    (hDisjoint : path.Pairwise fun s t => ∀ i, s.hits i → ¬t.hits i) :
    let out := cacheIntervalCycle T path
    (∀ a, WeightedBlockTree.blockDirection out.1.blocks a = intervalDirection path (leafOffset false a)) ∧
      out.1.denominator = ∑ a : BlockLeaf h, ((T.cellAt a).1 : ℤ) *
        WeightedBlockTree.blockDirection out.1.blocks a ^ 2 ∧
      out.1.blocks.length ≤ 2 * (h + 1) * path.length ∧
      out.2 ≤ (2 * (h + 1) ^ 2 + (h + 2) * (2 * (h + 1)) + 1) * path.length := by
  induction path with
  | nil => simp [cacheIntervalCycle, WeightedBlockTree.blockDirection, intervalDirection]
  | cons s ss ih =>
    obtain ⟨hMiss, hTail⟩ := List.pairwise_cons.mp hDisjoint
    obtain ⟨hDir, hNorm, hSpace, hTime⟩ := ih hTail
    let tail := (cacheIntervalCycle T ss).1
    let cover := dyadicIntervalCover h s.lo s.hi
    obtain ⟨hBlocks, hDen, hReads⟩ := cacheAddresses_spec T hT s.sign cover.1 tail
    obtain ⟨hAt, hLen, hSplit⟩ := dyadicIntervalCover_spec h s.lo s.hi
    have hWrite (a : BlockLeaf h) :
        WeightedBlockTree.blockDirection (cacheIntervalCycle T (s :: ss)).1.blocks a =
          intervalDirection (s :: ss) (leafOffset false a) := by
      change WeightedBlockTree.blockDirection (cacheAddresses T s.sign cover.1 tail).1.blocks a = _
      rw [hBlocks, blockDirection_append, hDir]
      change WeightedBlockTree.blockDirection (signedIntervalBlocks h s.lo s.hi s.sign) a + _ = _
      rw [signedIntervalBlocks_direction]
      rfl
    refine ⟨hWrite, ?_, ?_, ?_⟩
    · change (cacheAddresses T s.sign cover.1 tail).1.denominator = _
      rw [hDen, hNorm, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      have hCov := hAt a
      change coveredCount a cover.1 = _ at hCov
      simp only [hWrite, hDir, hCov]
      by_cases ha : s.hits (leafOffset false a)
      · have hEmpty := intervalDirection_miss (leafOffset false a) ss fun t ht => hMiss t ht _ ha
        have hp : s.lo ≤ leafOffset false a ∧ leafOffset false a < s.hi := ha
        change _ = ((T.cellAt a).1 : ℤ) *
          ((if s.hits (leafOffset false a) then s.sign else 0) + intervalDirection ss (leafOffset false a)) ^ 2
        simp [ha, hp, hEmpty]
      · have hp : ¬(s.lo ≤ leafOffset false a ∧ leafOffset false a < s.hi) := ha
        change _ = ((T.cellAt a).1 : ℤ) *
          ((if s.hits (leafOffset false a) then s.sign else 0) + intervalDirection ss (leafOffset false a)) ^ 2
        simp only [ha, hp, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add]
    · change (cacheAddresses T s.sign cover.1 tail).1.blocks.length ≤ _
      simp only [hBlocks, List.length_append, List.length_map, List.length_cons, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add hLen hSpace |>.trans_eq (Nat.add_comm _ _)
    · change (cacheIntervalCycle T ss).2 + cover.2 + (cacheAddresses T s.sign cover.1 tail).2 + 1 ≤ _
      have hVisit := hReads.trans (Nat.mul_le_mul_left (h + 2) hLen)
      rw [List.length_cons, Nat.mul_succ]
      change cover.2 ≤ 2 * (h + 1) ^ 2 at hSplit
      omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WeightedBlockTree
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CycleConvergence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!

# Exact integer cycle updates from signed dyadic blocks
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

abbrev BlockLeaf (h : ℕ) := Fin h → Bool

variable {h : ℕ}

/-- A leaf address is in the selected subtree precisely when its prefix
agrees with the descents of the block address. -/
def BlockAddress.includes : {h : ℕ} → BlockAddress h → BlockLeaf h → Bool
  | _, .root, _ => true
  | _, .left b, a => !a 0 && b.includes (fun i => a i.succ)
  | _, .right b, a => a 0 && b.includes (fun i => a i.succ)

/-- Read one logical leaf including every ancestor's lazy offset. -/
def WeightedBlockTree.cellAt : {h : ℕ} → WeightedBlockTree h → BlockLeaf h → ℕ × ℤ
  | _, .leaf r f, _ => (r, f)
  | _, .node _ _ tag left right, a =>
    let p := if a 0 then cellAt right (fun i => a i.succ) else cellAt left (fun i => a i.succ)
    (p.1, p.2 + tag)

/-- Partition all leaf addresses into the two child address sets. -/
theorem sum_blockLeaves {α : Type} [AddCommMonoid α] (f : BlockLeaf (h + 1) → α) :
    (∑ a, f a) = (∑ a : BlockLeaf h, f (Fin.cons false a)) + ∑ a : BlockLeaf h, f (Fin.cons true a) := by
  let e : Bool × BlockLeaf h ≃ BlockLeaf (h + 1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  exact add_comm _ _

namespace WeightedBlockTree

/-- The root maintains exactly the sums evaluated by the coordinate
semantics. -/
theorem root_at (T : WeightedBlockTree h) (hT : T.consistent) :
    T.weight = (∑ a, (T.cellAt a).1) ∧
      T.moment = (∑ a, ((T.cellAt a).1 : ℤ) * (T.cellAt a).2) := by
  induction T with
  | leaf r f =>
    simp [weight, moment, cellAt]
  | node total mom tag l r ihL ihR =>
    obtain ⟨hlc, hrc, hTot, hMom⟩ := hT
    obtain ⟨hL, hLm⟩ := ihL hlc
    obtain ⟨hR, hRm⟩ := ihR hrc
    change total = _ ∧ mom = _
    rw [sum_blockLeaves, sum_blockLeaves, hMom, hTot]
    simp only [cellAt, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true, mul_add,
      sum_add_distrib, ← sum_mul, ← Nat.cast_sum, ← hL, ← hR, ← hLm, ← hRm]
    constructor
    · trivial
    · push_cast
      ring

/-- An addressed read returns the resistance and weighted flow restricted
to its exact dyadic block. -/
theorem readBlock_at (b : BlockAddress h) (T : WeightedBlockTree h) (hT : T.consistent) :
    (readBlock b T).1.1 = (∑ a, if b.includes a then (T.cellAt a).1 else 0) ∧
    (readBlock b T).1.2 = (∑ a, if b.includes a then ((T.cellAt a).1 : ℤ) * (T.cellAt a).2 else 0) := by
  induction b with
  | root => simpa only [BlockAddress.includes, ↓reduceIte, readBlock] using T.root_at hT
  | left b ih =>
    cases T with
    | node _ _ tag l _ =>
      obtain ⟨hW, hM⟩ := ih l hT.1
      constructor
      · simpa only [readBlock, sum_blockLeaves, BlockAddress.includes, cellAt, Fin.cons_zero, Fin.cons_succ,
          Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, sum_const_zero, add_zero] using hW
      · simp only [readBlock, sum_blockLeaves, BlockAddress.includes, cellAt, Fin.cons_zero, Fin.cons_succ,
          Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          sum_const_zero, add_zero, mul_add, ite_add_zero, sum_add_distrib, ← hM, hW]
        rw [Nat.cast_sum, sum_mul]
        congr 1
        exact sum_congr rfl fun a _ => by by_cases hb : b.includes a <;> simp [hb]
  | right b ih =>
    cases T with
    | node _ _ tag _ r =>
      obtain ⟨hW, hM⟩ := ih r hT.2.1
      constructor
      · simpa only [readBlock, sum_blockLeaves, BlockAddress.includes, cellAt, Fin.cons_zero, Fin.cons_succ,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add] using hW
      · simp only [readBlock, sum_blockLeaves, BlockAddress.includes, cellAt, Fin.cons_zero, Fin.cons_succ,
          Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add,
          mul_add, ite_add_zero, sum_add_distrib, ← hM, hW]
        rw [Nat.cast_sum, sum_mul]
        congr 1
        exact sum_congr rfl fun a _ => by by_cases hb : b.includes a <;> simp [hb]

/-- The coordinate update changes flow only on the addressed block. -/
theorem writeBlock_at (δ : ℤ) (b : BlockAddress h) (T : WeightedBlockTree h) (a : BlockLeaf h) :
    ((writeBlock δ b T).1.cellAt a).1 = (T.cellAt a).1 ∧
    ((writeBlock δ b T).1.cellAt a).2 = (T.cellAt a).2 + (if b.includes a then δ else 0) := by
  induction b with
  | root =>
    cases T with
    | leaf => exact ⟨rfl, rfl⟩
    | node _ _ tag l r =>
      cases ha : a 0 <;> simp [writeBlock, addToBlockRoot, cellAt, BlockAddress.includes, ha, add_assoc]
  | left b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨hw, hf⟩ := ih l (fun i => a i.succ)
      cases ha : a 0 <;> simp [writeBlock, join, cellAt, BlockAddress.includes, ha, hw, hf,
        add_right_comm]
  | right b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨hw, hf⟩ := ih r (fun i => a i.succ)
      cases ha : a 0 <;> simp [writeBlock, join, cellAt, BlockAddress.includes, ha, hw, hf,
        add_right_comm]

/-- The cycle direction seen by the dense model is the sum of the signed
block indicators. Overlapping blocks add their contributions. -/
def blockDirection (blocks : List (BlockAddress h × ℤ)) (a : BlockLeaf h) : ℤ :=
  (blocks.map fun b => if b.1.includes a then b.2 else 0).sum

/-- Read the weighted cycle residual using only the block moments. -/
def readCycleBlocks (T : WeightedBlockTree h) : List (BlockAddress h × ℤ) → ℤ × ℕ
  | [] => (0, 0)
  | (b, weight) :: blocks =>
    let ((_, mom), visits) := readBlock b T
    let (tail, count) := readCycleBlocks T blocks
    (weight * mom + tail, visits + count)

/-- The read is the dense weighted cycle residual, and the total visits
are bounded before fixing any flow, tree data, or block addresses. -/
theorem readCycleBlocks_spec (T : WeightedBlockTree h) (hT : T.consistent)
    (blocks : List (BlockAddress h × ℤ)) :
    (readCycleBlocks T blocks).1 = ∑ a, ((T.cellAt a).1 : ℤ) * (T.cellAt a).2 * blockDirection blocks a ∧
      (readCycleBlocks T blocks).2 ≤ (h + 1) * blocks.length := by
  induction blocks with
  | nil => simp [readCycleBlocks, blockDirection]
  | cons row blocks ih =>
    rcases row with ⟨b, weight⟩
    obtain ⟨hVal, hCount⟩ := ih
    constructor
    · simp only [readCycleBlocks, (readBlock_at b T hT).2, hVal, blockDirection, List.map_cons, List.sum_cons,
        mul_add, sum_add_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      split <;> ring
    · change (readBlock b T).2 + (readCycleBlocks T blocks).2 ≤ _
      exact (Nat.add_le_add ((block_visits b T 0).1.trans_le
        (Nat.succ_le_succ b.depth_le)) hCount).trans_eq
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; exact Nat.add_comm _ _)

/-- Apply each signed block update along a cycle, keeping the actual visit
count of the lazy writes. -/
def writeCycleBlocks (δ : ℤ) : List (BlockAddress h × ℤ) → WeightedBlockTree h → WeightedBlockTree h × ℕ
  | [], T => (T, 0)
  | (b, weight) :: blocks, T =>
    let (next, current) := writeBlock (δ * weight) b T
    let (out, remaining) := writeCycleBlocks δ blocks next
    (out, current + remaining)

/-- Writing the signed blocks preserves the caches and realizes the dense
cycle direction at every coordinate. -/
theorem writeCycleBlocks_spec (δ : ℤ) (blocks : List (BlockAddress h × ℤ))
    (T : WeightedBlockTree h) (hT : T.consistent) :
    let r := writeCycleBlocks δ blocks T
    r.1.consistent ∧ r.2 ≤ (h + 1) * blocks.length ∧
      ∀ a, (r.1.cellAt a).1 = (T.cellAt a).1 ∧
        (r.1.cellAt a).2 = (T.cellAt a).2 + δ * blockDirection blocks a := by
  induction blocks generalizing T with
  | nil => simp [writeCycleBlocks, blockDirection, hT]
  | cons row blocks ih =>
    rcases row with ⟨b, weight⟩
    let next := (writeBlock (δ * weight) b T).1
    obtain ⟨hKeep, hCount, hAt⟩ := ih next (writeBlock_refines b T hT (δ * weight)).2
    refine ⟨hKeep, ?_, fun a => ?_⟩
    · change (writeBlock (δ * weight) b T).2 + (writeCycleBlocks δ blocks next).2 ≤ _
      exact (Nat.add_le_add ((block_visits b T (δ * weight)).2.trans_le
        (Nat.succ_le_succ b.depth_le)) hCount).trans_eq
          (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; exact Nat.add_comm _ _)
    · obtain ⟨hr, hf⟩ := hAt a
      obtain ⟨hw, hm⟩ := writeBlock_at (δ * weight) b T a
      refine ⟨hr.trans hw, ?_⟩
      change ((writeCycleBlocks δ blocks next).1.cellAt a).2 = _
      rw [hf]
      change ((writeBlock (δ * weight) b T).1.cellAt a).2 + _ = _
      rw [hm]
      simp only [blockDirection, List.map_cons, List.sum_cons, mul_add]
      split <;> ring

/-- Use the cached cycle norm, query the residual, and write the signed
correction on the same block decomposition. -/
def executeBlockCorrection (T : WeightedBlockTree h) (blocks : List (BlockAddress h × ℤ))
    (denominator : ℤ) : WeightedBlockTree h × ℕ :=
  let (residual, nRead) := readCycleBlocks T blocks
  let (out, nWrite) := writeCycleBlocks (-residual / denominator) blocks T
  (out, nRead + nWrite)

/-- A cached norm computed for these weighted coordinates implements the
same integer correction as the dense solver. The two traversals together
visit at most twice the height bound per supplied block. -/
theorem executeBlockCorrection_spec (T : WeightedBlockTree h) (hT : T.consistent)
    (blocks : List (BlockAddress h × ℤ)) (denominator : ℤ)
    (hDen : denominator = ∑ a, ((T.cellAt a).1 : ℤ) * blockDirection blocks a ^ 2) :
    let r := executeBlockCorrection T blocks denominator
    r.1.consistent ∧ r.2 ≤ 2 * (h + 1) * blocks.length ∧
      ∀ a, (r.1.cellAt a).1 = (T.cellAt a).1 ∧
        (r.1.cellAt a).2 = stepIntegerCycle (fun a => (T.cellAt a).1) (fun a => (T.cellAt a).2)
          (blockDirection blocks) a := by
  let δ := -(readCycleBlocks T blocks).1 / denominator
  obtain ⟨hRead, hCount⟩ := readCycleBlocks_spec T hT blocks
  obtain ⟨hKeep, hWrite, hAt⟩ := writeCycleBlocks_spec δ blocks T hT
  have hStep : δ = integerCycleNumerator (fun a => (T.cellAt a).1)
      (fun a => (T.cellAt a).2) (blockDirection blocks) 1 := by
    simp only [δ, hRead, hDen, integerCycleNumerator, Nat.cast_one, mul_one]
  refine ⟨hKeep, ?_, ?_⟩
  · change (readCycleBlocks T blocks).2 + (writeCycleBlocks δ blocks T).2 ≤ _
    exact (Nat.add_le_add hCount hWrite).trans_eq (by ring)
  · intro a
    exact ⟨(hAt a).1, ((hAt a).2).trans (by rw [hStep]; rfl)⟩

end WeightedBlockTree
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

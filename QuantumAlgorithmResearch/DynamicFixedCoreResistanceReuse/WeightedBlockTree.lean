module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!

# A counted lazy tree for weighted path blocks
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- A path to a dyadic block in a perfect binary tree. Each descent selects
one child; the root address selects the entire tree. -/
inductive BlockAddress : ℕ → Type
  | root {h : ℕ} : BlockAddress h
  | left {h : ℕ} : BlockAddress h → BlockAddress (h + 1)
  | right {h : ℕ} : BlockAddress h → BlockAddress (h + 1)

/-- The address length is defined only for the cost statement. -/
def BlockAddress.depth {h : ℕ} : BlockAddress h → ℕ
  | .root => 0
  | .left b | .right b => b.depth + 1

/-- Each address takes at most one descent per level. -/
theorem BlockAddress.depth_le {h : ℕ} (b : BlockAddress h) : b.depth ≤ h := by
  induction b with
  | root => exact Nat.zero_le _
  | left b ih | right b ih => exact Nat.succ_le_succ ih

/-- Integer flow leaves carry their edge resistance. A node stores the total
resistance, weighted flow and an increment applying to every leaf below it. -/
inductive WeightedBlockTree : ℕ → Type
  | leaf (resistance : ℕ) (flow : ℤ) : WeightedBlockTree 0
  | node {h : ℕ} (total : ℕ) (moment lazyAdd : ℤ) (left right : WeightedBlockTree h) :
      WeightedBlockTree (h + 1)

namespace WeightedBlockTree

variable {h : ℕ}

def weight : WeightedBlockTree h → ℕ
  | .leaf r _ => r
  | .node r _ _ _ _ => r

def moment : WeightedBlockTree h → ℤ
  | .leaf r f => (r : ℤ) * f
  | .node _ m _ _ _ => m

/-- Shift one subtree by changing its root entry. -/
def addToBlockRoot (δ : ℤ) : WeightedBlockTree h → WeightedBlockTree h
  | .leaf r f => .leaf r (f + δ)
  | .node r m tag l r' => .node r (m + (r : ℤ) * δ) (tag + δ) l r'

/-- Rebuild a node from its children's maintained moments. -/
def join (tag : ℤ) (l r : WeightedBlockTree h) : WeightedBlockTree (h + 1) :=
  let a := l.weight + r.weight
  .node a (l.moment + r.moment + (a : ℤ) * tag) tag l r

/-- The cache invariant refers solely to the data stored in child nodes. -/
def consistent : {h : ℕ} → WeightedBlockTree h → Prop
  | _, .leaf _ _ => True
  | _, .node a m tag l r => consistent l ∧ consistent r ∧ a = l.weight + r.weight ∧
      m = l.moment + r.moment + (a : ℤ) * tag

/-- The rebuilt node has consistent cached weights and moments. -/
theorem join_consistent (tag : ℤ) (l r : WeightedBlockTree h)
    (hl : l.consistent) (hr : r.consistent) : (join tag l r).consistent :=
  ⟨hl, hr, rfl, rfl⟩

/-- Shifting a root leaves the total resistance unchanged. -/
theorem addToBlockRoot_weight (δ : ℤ) (T : WeightedBlockTree h) :
    (T.addToBlockRoot δ).weight = T.weight := by cases T <;> rfl

/-- The weighted flow shifts by the total resistance times the added flow. -/
theorem addToBlockRoot_moment (δ : ℤ) (T : WeightedBlockTree h) :
    (T.addToBlockRoot δ).moment = T.moment + (T.weight : ℤ) * δ := by
  cases T with
  | leaf r f => simp only [addToBlockRoot, moment, weight, mul_add]
  | node w m t l r => rfl

/-- Updating a lazy root preserves the representation invariant. -/
theorem addToBlockRoot_consistent (δ : ℤ) (T : WeightedBlockTree h) (hT : T.consistent) :
    (T.addToBlockRoot δ).consistent := by
  cases T with
  | leaf => trivial
  | node a m tag l r =>
    obtain ⟨hl, hr, hw, hm⟩ := hT
    refine ⟨hl, hr, hw, ?_⟩
    rw [hm]
    ring

/-- A read follows one root-to-block path, accumulating the contribution of
the lazy entries it visits. The second component counts inspected nodes. -/
def readBlock : {h : ℕ} → BlockAddress h → WeightedBlockTree h → (ℕ × ℤ) × ℕ
  | _, .root, T => ((T.weight, T.moment), 1)
  | _, .left b, .node _ _ tag l _ =>
    let ((a, m), visits) := readBlock b l
    ((a, m + (a : ℤ) * tag), visits + 1)
  | _, .right b, .node _ _ tag _ r =>
    let ((a, m), visits) := readBlock b r
    ((a, m + (a : ℤ) * tag), visits + 1)

/-- A write changes the selected root lazily and rebuilds the visited
ancestors. The counter also counts newly constructed nodes. -/
def writeBlock (δ : ℤ) : {h : ℕ} → BlockAddress h → WeightedBlockTree h → WeightedBlockTree h × ℕ
  | _, .root, T => (T.addToBlockRoot δ, 1)
  | _, .left b, .node _ _ tag l r =>
    let (l', visits) := writeBlock δ b l
    (join tag l' r, visits + 1)
  | _, .right b, .node _ _ tag l r =>
    let (r', visits) := writeBlock δ b r
    (join tag l r', visits + 1)

/-- The exact counts of the two operations are independent of resistance
values, cached flows, and the lazy increments. -/
theorem block_visits (b : BlockAddress h) (T : WeightedBlockTree h) (δ : ℤ) :
    (readBlock b T).2 = b.depth + 1 ∧ (writeBlock δ b T).2 = b.depth + 1 := by
  induction b with
  | root => exact ⟨rfl, rfl⟩
  | left b ih =>
    cases T with
    | node _ _ _ l _ => simp [readBlock, writeBlock, BlockAddress.depth, (ih l).1, (ih l).2]
  | right b ih =>
    cases T with
    | node _ _ _ _ r => simp [readBlock, writeBlock, BlockAddress.depth, (ih r).1, (ih r).2]

/-- Interpret each cell of a dense reference list after an additive shift. -/
def shiftCells (δ : ℤ) (xs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  xs.map (fun p => (p.1, p.2 + δ))

/-- Decode the entire logical flow. The executed block operations do not call this function. -/
def cells : {h : ℕ} → WeightedBlockTree h → List (ℕ × ℤ)
  | _, .leaf r f => [(r, f)]
  | _, .node _ _ tag l r => shiftCells tag (cells l ++ cells r)

/-- Directly select the cells addressed by a block. -/
def blockCells : {h : ℕ} → BlockAddress h → WeightedBlockTree h → List (ℕ × ℤ)
  | _, .root, T => T.cells
  | _, .left b, .node _ _ tag l _ => shiftCells tag (blockCells b l)
  | _, .right b, .node _ _ tag _ r => shiftCells tag (blockCells b r)

def denseWeight (xs : List (ℕ × ℤ)) : ℕ := (xs.map Prod.fst).sum

def denseMoment (xs : List (ℕ × ℤ)) : ℤ := (xs.map (fun p => (p.1 : ℤ) * p.2)).sum

/-- A lazy offset changes the decoded weighted sum by the stated amount. -/
theorem shiftCells_summary (δ : ℤ) (xs : List (ℕ × ℤ)) :
    denseWeight (shiftCells δ xs) = denseWeight xs ∧
      denseMoment (shiftCells δ xs) = denseMoment xs + (denseWeight xs : ℤ) * δ := by
  induction xs with
  | nil => simp [denseWeight, denseMoment, shiftCells]
  | cons p xs ih =>
    simp only [shiftCells, denseWeight, denseMoment, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.1, ih.2, Nat.cast_add]
    exact ⟨rfl, by ring⟩

/-- The caches agree with the literal decoded resistance and flow table. -/
theorem cache_summary (T : WeightedBlockTree h) (hT : T.consistent) :
    T.weight = denseWeight T.cells ∧ T.moment = denseMoment T.cells := by
  induction T with
  | leaf r f => simp [weight, moment, cells, denseWeight, denseMoment]
  | node a m tag l r il ir =>
    obtain ⟨hl, hr, ha, hm⟩ := hT
    obtain ⟨hla, hlm⟩ := il hl
    obtain ⟨hra, hrm⟩ := ir hr
    obtain ⟨hW, hM⟩ := shiftCells_summary tag (l.cells ++ r.cells)
    rw [ha] at hm
    change a = _ ∧ m = _
    simp only [cells]
    rw [hW, hM, ha, hm, hla, hra, hlm, hrm]
    simp [denseMoment, denseWeight]

/-- A read returns the exact resistance and moment of the addressed cells. -/
theorem readBlock_refines (b : BlockAddress h) (T : WeightedBlockTree h) (hT : T.consistent) :
    (readBlock b T).1 = (denseWeight (blockCells b T), denseMoment (blockCells b T)) := by
  induction b with
  | root =>
    obtain ⟨ha, hm⟩ := T.cache_summary hT
    simp only [readBlock, blockCells, ha, hm]
  | left b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨ha, hm⟩ := shiftCells_summary tag (blockCells b l)
      change (((readBlock b l).1.1), (readBlock b l).1.2 + ((readBlock b l).1.1 : ℤ) * tag) = _
      rw [ih l hT.1]
      simp only [blockCells, ha, hm]
  | right b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨ha, hm⟩ := shiftCells_summary tag (blockCells b r)
      change (((readBlock b r).1.1), (readBlock b r).1.2 + ((readBlock b r).1.1 : ℤ) * tag) = _
      rw [ih r hT.2.1]
      simp only [blockCells, ha, hm]

/-- The dense specification updates exactly the selected block. -/
def changedCells (δ : ℤ) : {h : ℕ} → BlockAddress h → WeightedBlockTree h → List (ℕ × ℤ)
  | _, .root, T => shiftCells δ T.cells
  | _, .left b, .node _ _ tag l r => shiftCells tag (changedCells δ b l ++ r.cells)
  | _, .right b, .node _ _ tag l r => shiftCells tag (l.cells ++ changedCells δ b r)

/-- Shifting an entire subtree adds the increment to each represented flow
and leaves the resistance list alone. -/
theorem addToBlockRoot_cells (δ : ℤ) (T : WeightedBlockTree h) :
    (T.addToBlockRoot δ).cells = shiftCells δ T.cells := by
  cases T with
  | leaf => rfl
  | node _ _ tag l r =>
    simp only [cells, addToBlockRoot, shiftCells, List.map_map]
    apply congrArg (fun f => (l.cells ++ r.cells).map f)
    funext p
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    ring

/-- The update preserves the caches and realizes the dense fixed-point
operation on the addressed block. -/
theorem writeBlock_refines (b : BlockAddress h) (T : WeightedBlockTree h) (hT : T.consistent) (δ : ℤ) :
    (writeBlock δ b T).1.cells = changedCells δ b T ∧ (writeBlock δ b T).1.consistent := by
  induction b with
  | root => exact ⟨T.addToBlockRoot_cells δ, T.addToBlockRoot_consistent δ hT⟩
  | left b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨hc, hL⟩ := ih l hT.1
      refine ⟨?_, join_consistent _ _ _ hL hT.2.1⟩
      simp [writeBlock, cells, join, changedCells, hc]
  | right b ih =>
    cases T with
    | node _ _ tag l r =>
      obtain ⟨hc, hR⟩ := ih r hT.2.1
      refine ⟨?_, join_consistent _ _ _ hT.1 hR⟩
      simp [writeBlock, cells, join, changedCells, hc]

end WeightedBlockTree
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

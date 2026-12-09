module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-!

# Fixed-weight inclusion edges and coordinate masks

The full and masked degrees give the integer query budget once the
corresponding progress inequality is supplied.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace ExplicitQLS

open Finset

/-- Count elements by the finite-set sum, without converting to a list. -/
def countElements {β : Type*} (s : Finset β) : ℕ :=
  ∑ _ ∈ s, 1

/-- Counting one for each member agrees with finite-set cardinality. -/
@[simp] theorem countElements_eq_card {β : Type*} (s : Finset β) :
    countElements s = s.card := (Finset.card_eq_sum_ones s).symm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A low-to-high edge is determined by the set of newly inserted coordinates. -/
def upperNeighbors (low : Finset α) (gap : ℕ) : Finset (Finset α) :=
  (univ.powersetCard (countElements low + gap)).filter (low ⊆ ·)

/-- A high-to-low edge is determined by which coordinates are retained. -/
def lowerNeighbors (high : Finset α) (gap : ℕ) : Finset (Finset α) :=
  high.powersetCard (countElements high - gap)

/-- Upward neighbors when a query at coordinate `j` distinguishes the endpoints. -/
def upperMask (low : Finset α) (gap : ℕ) (j : α) : Finset (Finset α) :=
  (upperNeighbors low gap).filter fun high => j ∉ low ∧ j ∈ high

/-- Downward neighbors when a query at coordinate `j` distinguishes the endpoints. -/
def lowerMask (high : Finset α) (gap : ℕ) (j : α) : Finset (Finset α) :=
  (lowerNeighbors high gap).filter fun low => j ∈ high ∧ j ∉ low

/-- The two enumerations describe the same inclusion edge at the prescribed ranks. -/
theorem neighbor_iff (low high : Finset α) (gap : ℕ)
    (hcard : high.card = low.card + gap) :
    high ∈ upperNeighbors low gap ↔ low ∈ lowerNeighbors high gap := by
  simp [upperNeighbors, lowerNeighbors, hcard]

/-- A lower endpoint has as many neighbors as gap-subsets of its complement. -/
theorem upper_degree (low : Finset α) (gap : ℕ) :
    (upperNeighbors low gap).card = Nat.choose (Fintype.card α - low.card) gap := by
  unfold upperNeighbors
  simpa using card_filter_powersetCard_subset low univ (low.card + gap)
    (subset_univ low) (Nat.le_add_right _ _)

omit [Fintype α] [DecidableEq α] in
/-- A high endpoint has as many incoming neighbors as gap-subsets of its support. -/
theorem lower_degree (high : Finset α) (gap : ℕ) (hg : gap ≤ high.card) :
    (lowerNeighbors high gap).card = Nat.choose high.card gap := by
  rw [lowerNeighbors, countElements_eq_card, card_powersetCard, Nat.choose_symm hg]

/-- The upper query mask is empty if the low endpoint already contains the coordinate. -/
theorem upper_mask_empty (low : Finset α) (gap : ℕ) (j : α) (hj : j ∈ low) :
    upperMask low gap j = ∅ := by
  simp [upperMask, hj]

omit [Fintype α] in
/-- The lower query mask is empty if the high endpoint omits the coordinate. -/
theorem lower_mask_empty (high : Finset α) (gap : ℕ) (j : α) (hj : j ∉ high) :
    lowerMask high gap j = ∅ := by
  simp [lowerMask, hj]

/-- A distinguishing upward edge must insert the queried coordinate. -/
theorem upper_mask_degree (low : Finset α) (gap : ℕ) (j : α)
    (hj : j ∉ low) (hg : 0 < gap) :
    (upperMask low gap j).card =
      Nat.choose (Fintype.card α - low.card - 1) (gap - 1) := by
  have hs : (insert j low).card = low.card + 1 := card_insert_of_notMem hj
  have hset : upperMask low gap j =
      (univ.powersetCard (low.card + gap)).filter (insert j low ⊆ ·) := by
    ext high
    simp only [upperMask, upperNeighbors, countElements_eq_card, mem_filter, hj, insert_subset_iff]
    tauto
  rw [hset, card_filter_powersetCard_subset _ _ _
    (subset_univ _) (by omega), hs, card_univ]
  congr 1
  omega

omit [Fintype α] in
/-- A distinguishing downward edge must delete the queried coordinate. -/
theorem lower_mask_degree (high : Finset α) (gap : ℕ) (j : α)
    (hj : j ∈ high) (hg : 0 < gap) (hle : gap ≤ high.card) :
    (lowerMask high gap j).card = Nat.choose (high.card - 1) (gap - 1) := by
  have hset : lowerMask high gap j = (high.erase j).powersetCard (high.card - gap) := by
    ext low
    simp only [lowerMask, lowerNeighbors, countElements_eq_card, mem_filter, mem_powersetCard, hj, true_and]
    have hsub : low ⊆ high.erase j ↔ low ⊆ high ∧ j ∉ low := by
      constructor
      · intro h
        exact ⟨fun k hk => (mem_erase.mp (h hk)).2, fun hj' => (mem_erase.mp (h hj')).1 rfl⟩
      · rintro ⟨h, hn⟩ k hk
        exact mem_erase.mpr ⟨fun heq => hn (heq ▸ hk), h hk⟩
    rw [hsub]
    tauto
  rw [hset, card_powersetCard, card_erase_of_mem hj, ← Nat.choose_symm (by omega : gap - 1 ≤ high.card - 1)]
  congr 1
  omega

/-- The complementary weight slices have equal degree at both ends. -/
theorem complementary_degrees (low high : Finset α) (gap : ℕ)
    (hcard : high.card = low.card + gap)
    (hcomp : high.card = Fintype.card α - low.card) :
    (upperNeighbors low gap).card = (lowerNeighbors high gap).card := by
  rw [upper_degree, lower_degree high gap (by omega), hcomp]

/-- The ratio between full degree and nonzero masked degree is the high weight over the gap. -/
theorem degree_cross_mul (high gap : ℕ) (hg : 0 < gap) :
    gap * Nat.choose high gap = high * Nat.choose (high - 1) (gap - 1) := by
  cases high with
  | zero => simp [Nat.choose_eq_zero_of_lt hg]
  | succ high =>
    cases gap with
    | zero => omega
    | succ gap =>
      calc
        (gap + 1) * Nat.choose (high + 1) (gap + 1) =
            Nat.choose (high + 1) (gap + 1) * (gap + 1) := Nat.mul_comm _ _
        _ = (high + 1) * Nat.choose high gap := (Nat.add_one_mul_choose_eq high gap).symm

/-- Cancelling the positive mask degree gives the finite fixed-weight query budget. -/
theorem fixed_weight_budget (rows high gap Q : ℕ) (hg : 0 < gap) (hle : gap ≤ high)
    (hbudget : rows * Nat.choose high gap ≤
      64 * Q * Nat.choose (high - 1) (gap - 1)) :
    rows * high ≤ 64 * Q * gap := by
  let K := Nat.choose high gap
  let D := Nat.choose (high - 1) (gap - 1)
  change rows * K ≤ 64 * Q * D at hbudget
  have hD : 0 < D := Nat.choose_pos (by omega)
  have hratio : gap * K = high * D := degree_cross_mul high gap hg
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    (rows * high) * D = rows * (high * D) := Nat.mul_assoc _ _ _
    _ = (rows * K) * gap := by rw [← hratio]; ac_rfl
    _ ≤ (64 * Q * D) * gap := Nat.mul_le_mul_right _ hbudget
    _ = (64 * Q * gap) * D := by ac_rfl

end ExplicitQLS

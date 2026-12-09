module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!

The recursive Batcher schedule sorts every finite array of keys. The merge
proof follows the exact two halves of each circular Boolean interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BitonicCorrectness

/-- Index of the minimum followed by index of the maximum in one exchange. -/
abbrev Exchange := ℕ × ℕ

/-- Direct an exchange toward either increasing or decreasing order. -/
def directed (up : Bool) (i j : ℕ) : Exchange :=
  if up then (i, j) else (j, i)

/-- Translate both endpoints to the upper half. -/
def translate (offset : ℕ) (p : Exchange) : Exchange :=
  (offset + p.1, offset + p.2)

/-- The first `count` independent exchanges between the two halves. -/
def cross (up : Bool) (half count : ℕ) : List Exchange :=
  (List.range count).map fun i => directed up i (half + i)

/-- The recursive split and merge of a bitonic block. -/
def merge : ℕ → Bool → List Exchange
  | 0, _ => []
  | m + 1, up =>
    let half := 2 ^ m
    let sub := merge m up
    cross up half half ++ sub ++ sub.map (translate half)

/-- The Batcher sorter forms a bitonic block before each merge. -/
def sort : ℕ → Bool → List Exchange
  | 0, _ => []
  | m + 1, up =>
    sort m true ++ (sort m false).map (translate (2 ^ m)) ++ merge (m + 1) up

/-- Every exchange addresses two distinct positions of the block. -/
def Bounded (width : ℕ) (word : List Exchange) : Prop :=
  ∀ p ∈ word, p.1 < width ∧ p.2 < width ∧ p.1 ≠ p.2

private theorem cross_bounded (up : Bool) (n : ℕ) : Bounded (n + n) (cross up n n) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  cases up <;> simp only [directed, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem Bounded.left {n : ℕ} {word : List Exchange} (h : Bounded n word) :
    Bounded (n + n) word := by
  intro p hp
  obtain ⟨h₁, h₂, hne⟩ := h p hp
  exact ⟨by omega, by omega, hne⟩

private theorem Bounded.right {n : ℕ} {word : List Exchange} (h : Bounded n word) :
    Bounded (n + n) (word.map (translate n)) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁, h₂, hne⟩ := h q hq
  exact ⟨by simpa only [translate] using Nat.add_lt_add_left h₁ n,
    by simpa only [translate] using Nat.add_lt_add_left h₂ n,
    fun he => hne (Nat.add_left_cancel he)⟩

private theorem Bounded.append {n : ℕ} {a b : List Exchange}
    (ha : Bounded n a) (hb : Bounded n b) : Bounded n (a ++ b) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

/-- The merge does not address anything outside its block. -/
theorem merge_bounded (m : ℕ) (up : Bool) : Bounded (2 ^ m) (merge m up) := by
  induction m with
  | zero => simp [merge, Bounded]
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, merge]
    exact ((cross_bounded up (2 ^ m)).append ih.left).append ih.right

/-- The complete sorter and the merge use the same bounded addresses. -/
theorem sort_bounded (m : ℕ) (up : Bool) : Bounded (2 ^ m) (sort m up) := by
  induction m generalizing up with
  | zero => simp [sort, Bounded]
  | succ m ih =>
    rw [sort]
    apply Bounded.append
    · rw [pow_succ, Nat.mul_two]
      exact (ih true).left.append (ih false).right
    · exact merge_bounded (m + 1) up

/-- Twice the number of merge exchanges is depth-parameter times block size. -/
theorem merge_count (m : ℕ) (up : Bool) :
    2 * (merge m up).length = m * 2 ^ m := by
  induction m with
  | zero => simp [merge]
  | succ m ih =>
    simp only [merge, List.length_append, cross, List.length_map, List.length_range, pow_succ]
    calc
      _ = 2 * 2 ^ m + 2 * (2 * (merge m up).length) := by ring
      _ = _ := by rw [ih]; ring

/-- Four times the actual sorter length has the standard bitonic count. -/
theorem sort_count (m : ℕ) (up : Bool) :
    4 * (sort m up).length = m * (m + 1) * 2 ^ m := by
  induction m generalizing up with
  | zero => simp [sort]
  | succ m ih =>
    simp only [sort, List.length_append, List.length_map]
    calc
      _ = 4 * (sort m true).length + 4 * (sort m false).length +
          2 * (2 * (merge (m + 1) up).length) := by ring
      _ = _ := by rw [ih true, ih false, merge_count, pow_succ]; ring

/-- Interpret an oriented comparator as its two ordered key outputs. -/
def compare {α : Type} [LinearOrder α] (s : ℕ → α) (p : Exchange) (i : ℕ) : α :=
  if i = p.1 then min (s p.1) (s p.2)
  else if i = p.2 then max (s p.1) (s p.2)
  else s i

/-- Interpret an entire finite word on its current keys. -/
def execute {α : Type} [LinearOrder α] (word : List Exchange) (s : ℕ → α) : ℕ → α :=
  word.foldl compare s

/-- Concatenation runs the two words in forward execution order. -/
theorem execute_append {α : Type} [LinearOrder α] (a b : List Exchange) (s : ℕ → α) :
    execute (a ++ b) s = execute b (execute a s) :=
  List.foldl_append

private theorem execute_congr {α : Type} [LinearOrder α] {n : ℕ} {word : List Exchange}
    (hw : Bounded n word) {s t : ℕ → α} (hs : ∀ i < n, s i = t i) :
    ∀ i < n, execute word s i = execute word t i := by
  induction word generalizing s t with
  | nil => exact hs
  | cons p w ih =>
    change ∀ i < n, execute w (compare s p) i = execute w (compare t p) i
    apply ih (fun q hq => hw q (List.mem_cons_of_mem p hq))
    intro i hi
    obtain ⟨h₁, h₂, _⟩ := hw p List.mem_cons_self
    simp only [compare, hs i hi, hs _ h₁, hs _ h₂]

private theorem execute_frame {α : Type} [LinearOrder α]
    (word : List Exchange) (s : ℕ → α) (i : ℕ)
    (hi : ∀ p ∈ word, i ≠ p.1 ∧ i ≠ p.2) : execute word s i = s i := by
  induction word generalizing s with
  | nil => rfl
  | cons p w ih =>
    change execute w (compare s p) i = s i
    rw [ih _ (fun q hq => hi q (List.mem_cons_of_mem p hq))]
    obtain ⟨h₁, h₂⟩ := hi p List.mem_cons_self
    simp [compare, h₁, h₂]

private theorem execute_translate {α : Type} [LinearOrder α]
    (word : List Exchange) (s : ℕ → α) (n i : ℕ) :
    execute (word.map (translate n)) s (n + i) =
      execute word (fun j => s (n + j)) i := by
  induction word generalizing s with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, execute, List.foldl_cons]
    change execute (w.map (translate n)) (compare s (translate n p)) (n + i) =
      execute w (compare (fun j => s (n + j)) p) i
    rw [ih]
    congr 1
    funext j
    simp [compare, translate]

private theorem translate_frame {α : Type} [LinearOrder α]
    (word : List Exchange) (s : ℕ → α) {n i : ℕ} (hi : i < n) :
    execute (word.map (translate n)) s i = s i := by
  apply execute_frame
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  simp only [translate]
  omega

private theorem lower_frame {α : Type} [LinearOrder α] {n : ℕ} {word : List Exchange}
    (hw : Bounded n word) (s : ℕ → α) (j : ℕ) : execute word s (n + j) = s (n + j) := by
  apply execute_frame
  intro p hp
  obtain ⟨h₁, h₂, _⟩ := hw p hp
  omega

private theorem cross_eval {α : Type} [LinearOrder α] (up : Bool)
    (n count : ℕ) (hc : count ≤ n) (s : ℕ → α) (i : ℕ) :
    execute (cross up n count) s i =
    if i < count then (if up then min (s i) (s (n + i)) else max (s i) (s (n + i)))
    else if n ≤ i ∧ i < n + count then
      (if up then max (s (i - n)) (s i) else min (s (i - n)) (s i))
    else s i := by
  induction count generalizing i with
  | zero => simp [cross, execute]
  | succ j ih =>
    have hj : j < n := by omega
    have hij := ih hj.le
    rw [cross, List.range_succ, List.map_append, execute_append]
    change compare (execute (cross up n j) s) (directed up j (n + j)) i = _
    have hl : execute (cross up n j) s j = s j := by
      rw [hij]
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (by omega)]
    have hr : execute (cross up n j) s (n + j) = s (n + j) := by
      rw [hij]
      simp [show ¬(n + j < j) by omega]
    have hn0 : n ≠ 0 := by omega
    by_cases h₁ : i = j
    · subst i
      cases up
      · simp [compare, directed, hl, hr, hn0, max_comm]
      · simp [compare, directed, hl, hr]
    · by_cases h₂ : i = n + j
      · subst i
        have hnot : ¬n + j < j + 1 := by omega
        cases up
        · simp [compare, directed, hl, hr, hnot, min_comm]
        · simp [compare, directed, hl, hr, hn0, hnot]
      · have hp : (i < j + 1) = (i < j) := propext (by omega)
        have hq : (n ≤ i ∧ i < n + (j + 1)) = (n ≤ i ∧ i < n + j) := propext (by omega)
        cases up <;> simp [compare, directed, h₁, h₂, hp, hq, hij]

private theorem cyclic_min_max (n i t k : ℕ) (hn : 0 < n) :
    let a := decide ((i + t) % (n + n) < k)
    let b := decide ((n + i + t) % (n + n) < k)
    let residue := (i + t) % n
    min a b = decide (residue < k - n) ∧ max a b = decide (residue < min k n) := by
  dsimp only
  let r := (i + t) % (n + n)
  let s := (i + t) % n
  have hr : r < n + n := Nat.mod_lt _ (by omega)
  have hs : s < n := Nat.mod_lt _ hn
  have hsr : r % n = s := Nat.mod_mod_of_dvd (i + t) ⟨2, by omega⟩
  have hb : (n + i + t) % (n + n) = (n + r) % (n + n) := by
    rw [Nat.add_assoc]
    exact (Nat.add_mod_mod _ _ _).symm
  change min (decide (r < k)) (decide (_ < k)) = decide (s < k - n) ∧
    max (decide (r < k)) (decide (_ < k)) = decide (s < min k n)
  rw [hb]
  have hpair (r₁ r₂ : ℕ) (h₁ : r₁ = s) (h₂ : r₂ = s + n) :
      min (decide (r₁ < k)) (decide (r₂ < k)) = decide (s < k - n) ∧
      max (decide (r₁ < k)) (decide (r₂ < k)) = decide (s < min k n) := by
    subst r₁ r₂
    have hA : (s < min k n) = (s < k) := propext (by omega)
    have hB : (s < k - n) = (s + n < k) := propext (by omega)
    by_cases hsmall : s < k
    · by_cases hlarge : s + n < k <;> simp [hA, hB, hsmall, hlarge]
    · have hlarge : ¬s + n < k := by omega
      simp [hA, hB, hsmall, hlarge]
  by_cases h : r < n
  · rw [Nat.mod_eq_of_lt h] at hsr
    exact hpair _ _ hsr (by rw [Nat.mod_eq_of_lt (by omega : n + r < n + n)]; omega)
  · have hsub : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : r - n < n)]
    have hsub' : (n + r) % (n + n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : n + r - (n + n) < n + n)]
      omega
    rw [min_comm, max_comm]
    exact hpair _ _ (hsub'.trans (hsub.symm.trans hsr)) (by omega)

/-- A linearly sorted Boolean block with exactly `ones` set bits. -/
def orderedBit (up : Bool) (width ones i : ℕ) : Bool :=
  if up then decide (width - ones ≤ i) else decide (i < ones)

private theorem decide_iff_bool {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬q := fun he => hp (h.mpr he)
    simp [hp, hq]

private theorem ordered_join (up : Bool) (n k i : ℕ) (hk : k ≤ n + n) :
    let first := if up then k - n else min k n
    let second := if up then min k n else k - n
    (if i < n then orderedBit up n first i else orderedBit up n second (i - n)) =
      orderedBit up (n + n) k i := by
  cases up <;> simp only [orderedBit, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> apply decide_iff_bool <;> omega

/-- Opposite pairs of a circular interval separate low and high bits, and
recursive merges place all its set bits at the requested end. -/
theorem merge_circular (m : ℕ) (up : Bool) (s : ℕ → Bool) (k t : ℕ)
    (hk : k ≤ 2 ^ m) (hs : ∀ i < 2 ^ m, s i = decide ((i + t) % (2 ^ m) < k)) :
    ∀ i < 2 ^ m, execute (merge m up) s i = orderedBit up (2 ^ m) k i := by
  induction m generalizing s k t with
  | zero =>
    intro i hi
    have he : i = 0 := by simpa using hi
    subst i
    rw [show execute (merge 0 up) s 0 = s 0 from rfl, hs 0 hi]
    cases up
    · simp [orderedBit, Nat.mod_one]
    · simp only [orderedBit, ite_true, pow_zero, Nat.mod_one]
      exact decide_iff_bool (by omega)
  | succ m ih =>
    let n := (2 : ℕ) ^ m
    have hn : 0 < n := Nat.two_pow_pos m
    have hpow : 2 ^ (m + 1) = n + n := by rw [pow_succ, Nat.mul_two]
    rw [hpow] at hk hs ⊢
    let crossState := execute (cross up n n) s
    let first := if up then k - n else min k n
    let second := if up then min k n else k - n
    have hf (j : ℕ) (hj : j < n) : crossState j = decide ((j + t) % n < first) := by
      have hp := cyclic_min_max n j t k hn
      unfold crossState
      rw [cross_eval up n n le_rfl s, ite_eq_left hj, hs j (by omega), hs (n + j) (by omega)]
      cases up
      · exact hp.2
      · exact hp.1
    have hg (j : ℕ) (hj : j < n) : crossState (n + j) = decide ((j + t) % n < second) := by
      have hp := cyclic_min_max n j t k hn
      unfold crossState
      rw [cross_eval up n n le_rfl s, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
        hs j (by omega), hs (n + j) (by omega)]
      cases up
      · exact hp.1
      · exact hp.2
    have hfirst : first ≤ n := by
      cases up
      · exact min_le_right _ _
      · dsimp [first]
        omega
    have hsecond : second ≤ n := by
      cases up
      · dsimp [second]
        omega
      · exact min_le_right _ _
    intro i hi
    rw [merge, execute_append, execute_append]
    change execute ((merge m up).map (translate n)) (execute (merge m up) crossState) i = _
    have hj := ordered_join up n k i hk
    by_cases hil : i < n
    · rw [translate_frame _ _ hil, ih crossState first t hfirst hf i hil]
      simpa only [first, ite_eq_left hil] using hj
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have hji : j < n := by omega
      rw [execute_translate]
      have he := ih (fun a => execute (merge m up) crossState (n + a)) second t hsecond
        (fun a ha => (lower_frame (merge_bounded m up) crossState a).trans (hg a ha)) j hji
      rw [he]
      simpa only [second, ite_eq_right hil, Nat.add_sub_cancel_left] using hj

private theorem opposite_circular (n a b i : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hi : i < n + n) :
    (if i < n then orderedBit true n a i else orderedBit false n b (i - n)) =
      decide ((i + (n + a)) % (n + n) < a + b) := by
  by_cases h : i < n - a
  · have hl : i < n := by omega
    have hr : i + (n + a) < n + n := by omega
    rw [ite_eq_left hl, Nat.mod_eq_of_lt hr]
    simp [orderedBit, show ¬n - a ≤ i by omega, show ¬i + (n + a) < a + b by omega]
  · have hs : i + (n + a) - (n + n) < n + n := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hs]
    by_cases hit : i < n
    · simp [orderedBit, hit, show n - a ≤ i by omega,
        show i + (n + a) - (n + n) < a + b by omega]
    · simp only [ite_eq_right hit, orderedBit, Bool.false_eq_true, ite_false]
      exact decide_iff_bool (by omega)

/-- On arbitrary Boolean input the full sorter outputs a threshold word. -/
theorem sort_bits (m : ℕ) (up : Bool) (s : ℕ → Bool) :
    ∃ k ≤ 2 ^ m, ∀ i < 2 ^ m, execute (sort m up) s i = orderedBit up (2 ^ m) k i := by
  induction m generalizing up s with
  | zero =>
    refine ⟨if s 0 then 1 else 0, by split <;> decide, ?_⟩
    intro i hi
    have he : i = 0 := by simpa using hi
    subst i
    change s 0 = _
    cases up <;> cases s 0 <;> simp [orderedBit]
  | succ m ih =>
    let n := (2 : ℕ) ^ m
    have hpow : 2 ^ (m + 1) = n + n := by rw [pow_succ, Nat.mul_two]
    let prev := execute (sort m true) s
    let mid := execute ((sort m false).map (translate n)) prev
    obtain ⟨a, ha, hleft⟩ := ih true s
    obtain ⟨b, hb, hright⟩ := ih false (fun i => s (n + i))
    refine ⟨a + b, by rw [hpow]; omega, ?_⟩
    rw [sort, execute_append, execute_append]
    apply merge_circular (m + 1) up mid (a + b) (n + a) (by rw [hpow]; omega)
    intro i hi
    rw [hpow] at hi ⊢
    have he := opposite_circular n a b i ha hb hi
    by_cases h : i < n
    · rw [ite_eq_left h] at he
      exact (translate_frame _ prev h).trans ((hleft i h).trans he)
    · rw [ite_eq_right h] at he
      obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have hj : j < n := by omega
      rw [Nat.add_sub_cancel_left] at he
      unfold mid
      rw [execute_translate]
      exact (execute_congr (sort_bounded m false)
        (fun j _ => lower_frame (sort_bounded m true) s j) j hj).trans ((hright j hj).trans he)

private theorem threshold_compare (s : ℕ → ℕ) (p : Exchange) (k : ℕ) :
    compare (fun i => decide (k ≤ s i)) p =
      fun i => decide (k ≤ compare s p i) := by
  funext i
  unfold compare
  split
  · by_cases hx : k ≤ s p.1 <;> by_cases hy : k ≤ s p.2 <;> simp [hx, hy]
  · split
    · by_cases hx : k ≤ s p.1 <;> by_cases hy : k ≤ s p.2 <;> simp [le_max_iff, hx, hy]
    · rfl

private theorem threshold_execute (word : List Exchange) (s : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    execute word (fun j => decide (k ≤ s j)) i = decide (k ≤ execute word s i) := by
  induction word generalizing s with
  | nil => rfl
  | cons p w ih =>
    change execute w (compare (fun j => decide (k ≤ s j)) p) i = _
    rw [threshold_compare]
    exact ih _

/-- The actual Batcher network sorts all natural keys, including ties. -/
theorem sort_keys (m : ℕ) (s : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < 2 ^ m) :
    execute (sort m true) s i ≤ execute (sort m true) s j := by
  let k := execute (sort m true) s i
  obtain ⟨a, ha, hs⟩ := sort_bits m true (fun j => decide (k ≤ s j))
  have hi : i < 2 ^ m := lt_of_le_of_lt hij hj
  have hleft := hs i hi
  have hright := hs j hj
  rw [threshold_execute] at hleft hright
  have hl : 2 ^ m - a ≤ i := by simpa [k, orderedBit, eq_comm] using hleft
  have hr : 2 ^ m - a ≤ j := hl.trans hij
  exact of_decide_eq_true (by simpa [orderedBit, hr] using hright)

end ExplicitQLS.BitonicCorrectness

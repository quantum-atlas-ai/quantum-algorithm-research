module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchedLookupRichardson
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Range

/-!

A reversible propagation and readout word on sorted tagged records. The mutable
scratch and targets are explicit Boolean registers. Each instruction is a
guarded XOR, and the inverse scan executes the same gates in reverse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.PaidScan

/-- Immutable key, kind and table bit on one sorted record. -/
structure Record where
  key : ℕ
  table : Bool
  value : Bool

/-- The scratch and target bits are separate from the immutable records. -/
abbrev State := (ℕ → Bool) × (ℕ → Bool)

/-- Controlled XOR into a scan scratch or request target bit. -/
inductive Op where
  | carry (i : ℕ)
  | read (i : ℕ)

/-- The carried bit is either the installed table bit or its predecessor's bit
when the two records have the same address. -/
def carryValue (records : ℕ → Record) (scratch : ℕ → Bool) (i : ℕ) : Bool :=
  if (records i).table then (records i).value
  else match i with
    | 0 => false
    | j + 1 => if (records (j + 1)).key = (records j).key then scratch j else false

/-- The word's elementary reversible updates on the Boolean registers. -/
def step (records : ℕ → Record) : Op → State → State
  | .carry i, (scratch, target) =>
      (Function.update scratch i (Bool.xor (scratch i) (carryValue records scratch i)), target)
  | .read i, (scratch, target) =>
      (scratch, Function.update target i (Bool.xor (target i)
        (if (records i).table then false else scratch i)))

/-- Setting the current scratch bit cannot change its own control. -/
theorem carryValue_update (records : ℕ → Record) (scratch : ℕ → Bool) (i : ℕ) (v : Bool) :
    carryValue records (Function.update scratch i v) i = carryValue records scratch i := by
  cases i with
  | zero => simp [carryValue]
  | succ i => simp [carryValue]

/-- Each guarded XOR is an involution on arbitrary work and target bits. -/
theorem step_involutive (records : ℕ → Record) (op : Op) (s : State) :
    step records op (step records op s) = s := by
  rcases s with ⟨scratch, target⟩
  cases op with
  | carry i =>
    simp only [step, Prod.mk.injEq, and_true, Function.update_self, carryValue_update]
    funext j
    by_cases hj : j = i
    · subst j
      cases scratch i <;> cases carryValue records scratch i <;> simp
    · simp [Function.update_of_ne hj]
  | read i =>
    simp only [step, Prod.mk.injEq, true_and, Function.update_self]
    funext j
    by_cases hj : j = i
    · subst j
      cases target i <;> cases (if (records i).table then false else scratch i) <;> simp
    · simp [Function.update_of_ne hj]

/-- Evaluate the instructions in forward order on the supplied Boolean state. -/
def run (records : ℕ → Record) (word : List Op) (s : State) : State :=
  word.foldl (fun state op => step records op state) s

/-- Evaluating a concatenated word composes the two executions. -/
theorem run_append (records : ℕ → Record) (w₁ w₂ : List Op) (s : State) :
    run records (w₁ ++ w₂) s = run records w₂ (run records w₁ s) := by
  simp [run, List.foldl_append]

/-- Executing a word in reverse inverts its forward execution. -/
theorem run_reverse (records : ℕ → Record) (word : List Op) (s : State) :
    run records word.reverse (run records word s) = s := by
  induction word generalizing s with
  | nil => rfl
  | cons op tail ih =>
    rw [List.reverse_cons, run_append]
    change step records op (run records tail.reverse (run records tail (step records op s))) = s
    rw [ih, step_involutive]

/-- The scan's work register evolves independently of the target. -/
theorem run_scratch (records : ℕ → Record) (word : List Op) (s t : State)
    (h : s.1 = t.1) : (run records word s).1 = (run records word t).1 := by
  induction word generalizing s t with
  | nil => exact h
  | cons op word ih =>
    apply ih
    cases op <;> simp [step, h]

/-- A word of target XORs cannot change the scan scratch. -/
theorem run_reads_scratch (records : ℕ → Record) (positions : List ℕ) (s : State) :
    (run records (positions.map Op.read) s).1 = s.1 := by
  induction positions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact ih (step records (.read i) s)

/-- The scan word consists of the carries, the target XORs and the inverse carries. -/
def word (n : ℕ) : List Op :=
  let scan := (List.range n).map Op.carry
  scan ++ (List.range n).map Op.read ++ scan.reverse

/-- Executing the paid word restores even nonzero scan scratch after target updates. -/
theorem word_cleans_scratch (records : ℕ → Record) (n : ℕ) (s : State) :
    (run records (word n) s).1 = s.1 := by
  let scan := (List.range n).map Op.carry
  have h := run_scratch records scan.reverse
    (run records ((List.range n).map Op.read) (run records scan s)) (run records scan s)
    (run_reads_scratch records _ _)
  rw [run_reverse] at h
  unfold word
  rw [run_append, run_append]
  exact h

/-- Exactly three guarded XOR instructions are emitted per record. -/
theorem word_length (n : ℕ) : (word n).length = 3 * n := by
  simp [word]
  omega

/-- The value of the preceding installed table record in the same address block. -/
def prefixBit (records : ℕ → Record) : ℕ → Bool
  | 0 => if (records 0).table then (records 0).value else false
  | i + 1 =>
    if (records (i + 1)).table then (records (i + 1)).value
    else if (records (i + 1)).key = (records i).key then prefixBit records i else false

/-- The carried result uses only the prefix ending at its own position. -/
theorem prefixBit_congr (a b : ℕ → Record) (i : ℕ) (h : ∀ j ≤ i, a j = b j) :
    prefixBit a i = prefixBit b i := by
  induction i with
  | zero => simp [prefixBit, h 0 le_rfl]
  | succ i ih =>
    rw [prefixBit, prefixBit, h (i + 1) le_rfl, h i (by omega), ih (fun j hj => h j (by omega))]

/-- A table entry propagates across its entire contiguous key segment. -/
theorem prefixBit_matches_table (records : ℕ → Record) (value : ℕ → Bool)
    (tableRow requestRow : ℕ) (hr : tableRow ≤ requestRow)
    (htable : (records tableRow).table = true)
    (hkey : ∀ j, tableRow ≤ j → j ≤ requestRow → (records j).key = (records tableRow).key)
    (hvalue : ∀ j, (records j).table = true → (records j).value = value (records j).key) :
    prefixBit records requestRow = value (records requestRow).key := by
  have hbase (i : ℕ) (hi : (records i).table = true) :
      prefixBit records i = value (records i).key := by
    cases i <;> simp [prefixBit, hi, hvalue _ hi]
  induction requestRow with
  | zero =>
    have he : tableRow = 0 := by omega
    subst tableRow
    exact hbase 0 htable
  | succ j ih =>
    by_cases ht : (records (j + 1)).table = true
    · exact hbase (j + 1) ht
    · have hle : tableRow ≤ j := by
        by_contra! h
        have he : tableRow = j + 1 := by omega
        exact ht (he ▸ htable)
      have hp := ih hle (fun k hk hj => hkey k hk (by omega))
      have he : (records (j + 1)).key = (records j).key :=
        (hkey (j + 1) hr le_rfl).trans (hkey j hle (by omega)).symm
      simpa [prefixBit, ht, he] using hp

/-- A forward scan starting with clean work implements the prefix recurrence. -/
theorem run_carries_prefix (records : ℕ → Record) (target : ℕ → Bool) (n i : ℕ) :
    (run records ((List.range n).map Op.carry) (fun _ => false, target)).1 i =
      if i < n then prefixBit records i else false := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append]
    let st := run records ((List.range n).map Op.carry) (fun _ => false, target)
    change Function.update st.1 n (Bool.xor (st.1 n) (carryValue records st.1 n)) i = _
    by_cases hi : i = n
    · subst i
      rw [Function.update_self]
      have hn : st.1 n = false := by simpa using ih n
      rw [hn, ite_eq_left (Nat.lt_succ_self n)]
      cases n with
      | zero => simp [carryValue, prefixBit]
      | succ j =>
        have hj : st.1 j = prefixBit records j := by simpa using ih j
        simp [carryValue, prefixBit, hj]
    · rw [Function.update_of_ne hi]
      have hlt : i < n + 1 ↔ i < n := by omega
      simpa only [hlt] using ih i

/-- A carry never changes the user target. -/
theorem run_carries_target (records : ℕ → Record) (positions : List ℕ) (s : State) :
    (run records (positions.map Op.carry) s).2 = s.2 := by
  induction positions generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih (step records (.carry i) s)

/-- The read stage applies one guarded XOR to each in-range target. -/
theorem run_reads_target (records : ℕ → Record) (n : ℕ) (s : State) (i : ℕ) :
    (run records ((List.range n).map Op.read) s).2 i =
      Bool.xor (s.2 i) (if i < n ∧ (records i).table = false then s.1 i else false) := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append]
    let st := run records ((List.range n).map Op.read) s
    change Function.update st.2 n (Bool.xor (st.2 n)
      (if (records n).table then false else st.1 n)) i = _
    by_cases hi : i = n
    · subst i
      rw [Function.update_self]
      have hn : st.2 n = s.2 n := by simpa using ih n
      rw [hn, run_reads_scratch]
      cases (records n).table <;> simp [Nat.lt_succ_self n]
    · rw [Function.update_of_ne hi]
      have hlt : i < n + 1 ↔ i < n := by omega
      simpa only [hlt] using ih i

/-- The complete paid word acts as a clean XOR oracle on the in-range request
records, including duplicate addresses in a sorted block. -/
theorem word_reads_and_cleans (records : ℕ → Record) (n : ℕ) (target : ℕ → Bool) :
    run records (word n) (fun _ => false, target) =
      (fun _ => false, fun i => Bool.xor (target i)
        (if i < n ∧ (records i).table = false then prefixBit records i else false)) := by
  apply Prod.ext
  · exact word_cleans_scratch records n _
  · funext i
    unfold word
    rw [run_append, ← List.map_reverse, run_carries_target, run_append, run_reads_target,
      run_carries_target, run_carries_prefix]
    by_cases hi : i < n <;> cases ht : (records i).table <;> simp [hi, ht]

/-- The comparison key places a table record before requests with the same address. -/
def keyOrder (r : Record) : ℕ := 2 * r.key + if r.table then 0 else 1

/-- A recorded comparator outcome applies a transposition or the identity. -/
def replayCmp {n : ℕ} (p : Equiv.Perm (Fin n))
    (entry : (Fin n × Fin n) × Bool) : Equiv.Perm (Fin n) :=
  if entry.2 then (Equiv.swap entry.1.1 entry.1.2).trans p else p

/-- Execute and record each comparator, with the address and tag read from the
two current positions. The stored flag depends solely on the immutable keys. -/
def sortRecord {n : ℕ} (records : Fin n → Record) :
    List (Fin n × Fin n) → Equiv.Perm (Fin n) →
      Equiv.Perm (Fin n) × List ((Fin n × Fin n) × Bool)
  | [], p => (p, [])
  | cmp :: rest, p =>
    let flag := decide (keyOrder (records (p cmp.2)) < keyOrder (records (p cmp.1)))
    let next := sortRecord records rest (replayCmp p (cmp, flag))
    (next.1, (cmp, flag) :: next.2)

/-- Replaying the comparison log produces the actual permutation, and records
every attempted comparator, even when no swap was taken. -/
theorem sortRecord_log {n : ℕ} (records : Fin n → Record)
    (comparators : List (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    let out := sortRecord records comparators p
    out.1 = out.2.foldl replayCmp p ∧ out.2.length = comparators.length := by
  induction comparators generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons cmp rest ih =>
    simp only [sortRecord, List.foldl_cons, List.length_cons]
    exact ⟨(ih _).1, congrArg Nat.succ (ih _).2⟩

/-- Replaying a single switch twice on a routed list restores its routing. -/
theorem replayCmp_twice {n : ℕ} (p : Equiv.Perm (Fin n))
    (entry : (Fin n × Fin n) × Bool) : replayCmp (replayCmp p entry) entry = p := by
  rcases entry with ⟨⟨a, b⟩, flag⟩
  cases flag with
  | false => rfl
  | true =>
    apply Equiv.ext
    intro i
    simp [replayCmp]

/-- The reversed switch log restores the original routing without consulting
targets that may have been modified by the scan. -/
theorem replayCmp_reverse {n : ℕ} (p : Equiv.Perm (Fin n))
    (log : List ((Fin n × Fin n) × Bool)) :
    log.reverse.foldl replayCmp (log.foldl replayCmp p) = p := by
  induction log generalizing p with
  | nil => rfl
  | cons entry tail ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, replayCmp_twice]

/-- A run of the read circuit on the comparator-routed finite records, followed
by inverse routing of the output. The switch log also gives the actual sort work. -/
def routedRead {n : ℕ} (records : Fin n → Record) (comparators : List (Fin n × Fin n))
    (target : Fin n → Bool) : Fin n → Bool :=
  let out := sortRecord records comparators (Equiv.refl _)
  let sorted := fun i : ℕ => if hi : i < n then records (out.1 ⟨i, hi⟩) else ⟨0, false, false⟩
  let sortedTarget := fun i : ℕ => if hi : i < n then target (out.1 ⟨i, hi⟩) else false
  let executed := run sorted (word n) (fun _ => false, sortedTarget)
  fun i => executed.2 (out.1.symm i).val

/-- The observable lookup flips the original request exactly by the carried bit
at its routed position, and the local scratch is clean. -/
theorem routedRead_eq {n : ℕ} (records : Fin n → Record) (comparators : List (Fin n × Fin n))
    (target : Fin n → Bool) (i : Fin n) :
    let p := (sortRecord records comparators (Equiv.refl _)).1
    let sorted := fun j : ℕ => if hj : j < n then records (p ⟨j, hj⟩) else ⟨0, false, false⟩
    routedRead records comparators target i =
      Bool.xor (target i) (if (records i).table then false else prefixBit sorted (p.symm i).val) := by
  dsimp only
  unfold routedRead
  rw [word_reads_and_cleans]
  let p := (sortRecord records comparators (Equiv.refl (Fin n))).1
  let j := p.symm i
  have hj : j.val < n := j.isLt
  change (Bool.xor (if h : j.val < n then target (p ⟨j.val, h⟩) else false) _) = _
  have hji : p j = i := Equiv.apply_symm_apply p i
  have hj' : p ⟨j.val, hj⟩ = i := hji
  cases ht : (records i).table <;> simp [hj, hj', ht, j, p]

/-- The charged work at the comparator and guarded-XOR instruction level counts
all comparison and inverse switches and every scratch and target update. -/
theorem routedRead_instruction_count {n : ℕ} (records : Fin n → Record)
    (comparators : List (Fin n × Fin n)) :
    let log := (sortRecord records comparators (Equiv.refl _)).2
    log.length + (word n).length + log.reverse.length = 2 * comparators.length + 3 * n := by
  simp only [List.length_reverse, word_length, (sortRecord_log records comparators (Equiv.refl _)).2]
  omega

end ExplicitQLS.PaidScan

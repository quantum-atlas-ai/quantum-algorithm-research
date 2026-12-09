module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BooleanSynthesis
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BitonicCorrectness

/-!

The padded bitonic word enumerates the disjoint bit-stride pairs in each
layer. Every comparator is lowered to the same fixed Boolean gate vocabulary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BitonicWords

open BooleanSynthesis

/-- The lower index for a pair in a layer with gap 2^j. It inserts a zero at
bit j of the rank of the pair. -/
def lowerIndex (j rank : ℕ) : ℕ :=
  (rank / 2 ^ j) * (2 * 2 ^ j) + rank % 2 ^ j

/-- Orient comparison at a pair by the enclosing bitonic stage. -/
def directedPair (stage j rank : ℕ) : ℕ × ℕ :=
  let i := lowerIndex j rank
  let k := i + 2 ^ j
  if i.testBit stage then (k, i) else (i, k)

/-- A full layer of the bitonic network on 2^m slots. -/
def compareLayer (m stage j : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ (m - 1))).map (directedPair stage j)

/-- A bitonic stage compares in decreasing stride, ending with adjacent pairs. -/
def compareStage (m stage : ℕ) : List (ℕ × ℕ) :=
  (List.range stage).reverse.flatMap (compareLayer m stage)

/-- The recursive Batcher exchanges used for the padded batch. -/
def sortNetwork (m : ℕ) : List (ℕ × ℕ) :=
  BitonicCorrectness.sort m true

/-- In a genuine layer every pair is in range, and its endpoints are distinct. -/
theorem pair_positions {m stage j rank : ℕ} (hj : j < m) (hrank : rank < 2 ^ (m - 1)) :
    let p := directedPair stage j rank
    p.1 < 2 ^ m ∧ p.2 < 2 ^ m ∧ p.1 ≠ p.2 := by
  have he : m - 1 - j + j = m - 1 := by omega
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have hq : rank / 2 ^ j < 2 ^ (m - 1 - j) :=
    (Nat.div_lt_iff_lt_mul hp).2 (by rwa [← pow_add, he])
  have hm : rank % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
  have ht : (rank / 2 ^ j + 1) * (2 * 2 ^ j) ≤ 2 ^ m := by
    calc
      _ ≤ 2 ^ (m - 1 - j) * (2 * 2 ^ j) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (2 ^ (m - 1 - j) * 2 ^ j) := by ac_rfl
      _ = 2 ^ m := by rw [← pow_add, he, ← pow_succ']; congr 1; omega
  have hb : lowerIndex j rank + 2 ^ j < 2 ^ m := by
    apply lt_of_lt_of_le _ ht
    unfold lowerIndex
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul]
    omega
  unfold directedPair
  dsimp only
  split <;> omega

/-- Every comparator in the full word uses valid distinct addressed slots. -/
theorem network_positions (m : ℕ) (pair : ℕ × ℕ) (hp : pair ∈ sortNetwork m) :
    pair.1 < 2 ^ m ∧ pair.2 < 2 ^ m ∧ pair.1 ≠ pair.2 :=
  BitonicCorrectness.sort_bounded m true pair hp

/-- The bounded compare-exchange word consumed by the routed scan. -/
def comparators (m : ℕ) : List (Fin (2 ^ m) × Fin (2 ^ m)) :=
  (sortNetwork m).attach.map (fun p =>
    let h := network_positions m p.val p.property
    (⟨p.val.1, h.1⟩, ⟨p.val.2, h.2.1⟩))

/-- The bounded comparator list contains the same instructions as the
address word used for primitive placement. -/
theorem comparators_length (m : ℕ) : (comparators m).length = (sortNetwork m).length := by
  simp [comparators]

/-- The comparison word routes the batch through the executable paid scan. -/
def readBatch (m : ℕ) (records : Fin (2 ^ m) → PaidScan.Record)
    (target : Fin (2 ^ m) → Bool) : Fin (2 ^ m) → Bool :=
  PaidScan.routedRead records (comparators m) target

/-- Twice the comparator count equals m(m+1) times the number of pairs per layer. -/
theorem network_count (m : ℕ) :
    2 * (sortNetwork m).length = m * (m + 1) * 2 ^ (m - 1) := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := BitonicCorrectness.sort_count (m + 1) true
    change 4 * (sortNetwork (m + 1)).length = (m + 1) * (m + 1 + 1) * 2 ^ (m + 1) at h
    rw [pow_succ, ← Nat.mul_assoc] at h
    rw [Nat.add_sub_cancel]
    omega

private def packetKeys {n : ℕ} (records : Fin n → PaidScan.Record) (p : Equiv.Perm (Fin n))
    (i : ℕ) : ℕ :=
  if hi : i < n then PaidScan.keyOrder (records (p ⟨i, hi⟩)) else 0

private theorem replay_keys {n : ℕ} (records : Fin n → PaidScan.Record) (p : Equiv.Perm (Fin n))
    (a b : Fin n) :
    packetKeys records (PaidScan.replayCmp p ((a, b), decide
      (PaidScan.keyOrder (records (p b)) < PaidScan.keyOrder (records (p a))))) =
      BitonicCorrectness.compare (packetKeys records p) (a.val, b.val) := by
  let l := PaidScan.keyOrder (records (p a))
  let r := PaidScan.keyOrder (records (p b))
  have ha : packetKeys records p a.val = l := dite_eq_left a.isLt
  have hb : packetKeys records p b.val = r := dite_eq_left b.isLt
  funext i
  rw [BitonicCorrectness.compare, ha, hb]
  change packetKeys records (PaidScan.replayCmp p ((a, b), decide (r < l))) i = _
  by_cases hs : r < l
  · have hr := hs.le
    simp only [PaidScan.replayCmp, hs, decide_true, ite_true, min_eq_right hr, max_eq_left hr]
    by_cases hi : i = a.val
    · subst i
      simp [packetKeys, a.isLt, r]
    · by_cases hj : i = b.val
      · subst i
        simp [packetKeys, hi, b.isLt, l]
      · by_cases hin : i < n
        · have hna : (⟨i, hin⟩ : Fin n) ≠ a := fun h => hi (congrArg Fin.val h)
          have hnb : (⟨i, hin⟩ : Fin n) ≠ b := fun h => hj (congrArg Fin.val h)
          simp [packetKeys, hi, hj, hin, Equiv.swap_apply_of_ne_of_ne hna hnb]
        · simp [packetKeys, hi, hj, hin]
  · have hl : l ≤ r := Nat.le_of_not_gt hs
    simp only [PaidScan.replayCmp, hs, decide_false, Bool.false_eq_true, ite_false,
      min_eq_left hl, max_eq_right hl]
    by_cases hi : i = a.val
    · subst i
      simpa using ha
    · by_cases hj : i = b.val
      · subst i
        simpa [hi] using hb
      · simp [hi, hj]

private theorem routed_keys {n : ℕ} (records : Fin n → PaidScan.Record)
    (word : List (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    packetKeys records (PaidScan.sortRecord records word p).1 =
      BitonicCorrectness.execute (word.map fun q => (q.1.val, q.2.val)) (packetKeys records p) := by
  induction word generalizing p with
  | nil => rfl
  | cons q w ih =>
    rcases q with ⟨a, b⟩
    simp only [PaidScan.sortRecord, List.map_cons, BitonicCorrectness.execute, List.foldl_cons]
    rw [ih, replay_keys]
    rfl

/-- The bounded schedule uses exactly the serialized comparator addresses. -/
theorem comparators_addresses (m : ℕ) :
    ((comparators m).map fun q => (q.1.val, q.2.val)) = sortNetwork m := by
  rw [comparators, List.map_map]
  exact List.attach_map_subtype_val _

/-- The exact bounded network consumed by the paid scan sorts all packet
keys globally, with table records ahead of same-address requests. -/
theorem readBatch_sorted (m : ℕ) (records : Fin (2 ^ m) → PaidScan.Record)
    (i j : Fin (2 ^ m)) (hij : i.val ≤ j.val) :
    let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
    PaidScan.keyOrder (records (p i)) ≤ PaidScan.keyOrder (records (p j)) := by
  let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
  change PaidScan.keyOrder (records (p i)) ≤ PaidScan.keyOrder (records (p j))
  have h := routed_keys records (comparators m) (Equiv.refl _)
  rw [comparators_addresses] at h
  have hi : packetKeys records p i.val = PaidScan.keyOrder (records (p i)) := dite_eq_left i.isLt
  have hj : packetKeys records p j.val = PaidScan.keyOrder (records (p j)) := dite_eq_left j.isLt
  rw [← hi, ← hj, h]
  exact BitonicCorrectness.sort_keys m (packetKeys records (Equiv.refl _)) hij j.isLt

/-- Addressed packet, reusable borrow-work, and comparison-log registers. -/
inductive NetworkWire where
  | packet (address bit : ℕ)
  | scratch (bit : ℕ)
  | log (instruction : ℕ)
  deriving DecidableEq

/-- Rename a comparator's wires in the addressed batch circuit. -/
def placeWire (pair : ℕ × ℕ) (instruction : ℕ) : Wire → NetworkWire
  | .left i => .packet pair.2 i
  | .right i => .packet pair.1 i
  | .borrow i => .scratch i
  | .flag => .log instruction

/-- Explicit wire substitution of one primitive gate. -/
def placeGate (pair : ℕ × ℕ) (instruction : ℕ) : Gate Wire → Gate NetworkWire
  | .x t => .x (placeWire pair instruction t)
  | .cnot a t => .cnot (placeWire pair instruction a) (placeWire pair instruction t)
  | .toffoli a c t => .toffoli (placeWire pair instruction a) (placeWire pair instruction c)
      (placeWire pair instruction t)


private theorem placeWire_injective (p : ℕ × ℕ) (instruction : ℕ) (h : p.1 ≠ p.2) :
    Function.Injective (placeWire p instruction) := by
  intro a b he
  cases a <;> cases b <;> simp_all [placeWire, Ne.symm h]

private theorem place_update (p : ℕ × ℕ) (instruction : ℕ) (h : p.1 ≠ p.2)
    (s : NetworkWire → Bool) (t : Wire) (v : Bool) :
    (Function.update s (placeWire p instruction t) v) ∘ placeWire p instruction =
      Function.update (s ∘ placeWire p instruction) t v := by
  funext i
  by_cases hi : i = t
  · subst i
    simp
  · simp [Function.comp_def, Function.update_of_ne hi,
      Function.update_of_ne (fun he => hi (placeWire_injective p instruction h he))]

private theorem place_step (p : ℕ × ℕ) (instruction : ℕ) (h : p.1 ≠ p.2)
    (s : NetworkWire → Bool) (g : Gate Wire) :
    step (placeGate p instruction g) s ∘ placeWire p instruction =
      step g (s ∘ placeWire p instruction) := by
  have he (a b : Wire) : placeWire p instruction a = placeWire p instruction b ↔ a = b :=
    (placeWire_injective p instruction h).eq_iff
  cases g with
  | x t => exact place_update p instruction h s t _
  | cnot a t =>
    by_cases ht : a = t <;> simp [placeGate, step, he, ht, place_update p instruction h]
  | toffoli a c t =>
    by_cases ha : a = t <;> by_cases hc : c = t <;>
      simp [placeGate, step, he, ha, hc, place_update p instruction h]

/-- The placed gate word executes the same comparator on real packet wires,
with its own comparison-log bit and reusable workspace. -/
theorem placed_run (p : ℕ × ℕ) (instruction : ℕ) (h : p.1 ≠ p.2)
    (s : NetworkWire → Bool) (w : List (Gate Wire)) :
    run (w.map (placeGate p instruction)) s ∘ placeWire p instruction =
      run w (s ∘ placeWire p instruction) := by
  induction w generalizing s with
  | nil => rfl
  | cons g w ih =>
    change run (List.map (placeGate p instruction) w) (step (placeGate p instruction g) s) ∘
      placeWire p instruction = run w (step g (s ∘ placeWire p instruction))
    rw [ih, place_step p instruction h]

/-- The fixed gates of one addressed comparator, with its indexed log bit. -/
def comparatorBlock (keyWidth payloadWidth : ℕ) (p : (ℕ × ℕ) × ℕ) : List (Gate NetworkWire) :=
  (comparatorWord keyWidth payloadWidth).map (placeGate p.1 p.2)

/-- The forward sorting word. The sort inverse is the reverse primitive word.
A logged comparator tests its second address against its first. -/
def compileSort (m keyWidth payloadWidth : ℕ) : List (Gate NetworkWire) :=
  (sortNetwork m).zipIdx.flatMap (comparatorBlock keyWidth payloadWidth)

/-- Exact count of primitive gates in the emitted bitonic word. -/
theorem compileSort_count (m keyWidth payloadWidth : ℕ) :
    (compileSort m keyWidth payloadWidth).length = (sortNetwork m).length *
      (10 * keyWidth + 1 + 3 * payloadWidth) := by
  have h (ls : List ((ℕ × ℕ) × ℕ)) :
      (ls.flatMap fun p => (comparatorWord keyWidth payloadWidth).map (placeGate p.1 p.2)).length =
        ls.length * (10 * keyWidth + 1 + 3 * payloadWidth) := by
    induction ls with
    | nil => simp
    | cons p ls ih => simp [comparatorWord_count, ih, Nat.succ_mul, Nat.add_comm]
  change ((sortNetwork m).zipIdx.flatMap fun p =>
    (comparatorWord keyWidth payloadWidth).map (placeGate p.1 p.2)).length = _
  simpa only [List.length_zipIdx] using h (sortNetwork m).zipIdx

/-- Sorting and undoing the sorting use this many fixed gates, with the
number of records padded to the same power of two used in the word. -/
theorem compileSort_roundtrip_count (m keyWidth payloadWidth : ℕ) :
    let w := compileSort m keyWidth payloadWidth
    (w ++ w.reverse).length = (m * (m + 1) * 2 ^ (m - 1)) *
      (10 * keyWidth + 1 + 3 * payloadWidth) := by
  simp only [List.length_append, List.length_reverse, ← Nat.two_mul,
    compileSort_count, ← Nat.mul_assoc, network_count]


/-- The comparison charges and the scan charges come from the same bounded
network on which the batch reader runs. -/
theorem readBatch_schedule (m : ℕ) (records : Fin (2 ^ m) → PaidScan.Record)
    (target : Fin (2 ^ m) → Bool) (i : Fin (2 ^ m)) :
    let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
    let sorted := fun j : ℕ => if hj : j < 2 ^ m then records (p ⟨j, hj⟩)
      else ⟨0, false, false⟩
    readBatch m records target i =
      Bool.xor (target i) (if (records i).table then false
        else PaidScan.prefixBit sorted (p.symm i).val) ∧
      (PaidScan.word (2 ^ m)).length = 3 * 2 ^ m := by
  exact ⟨PaidScan.routedRead_eq records (comparators m) target i, PaidScan.word_length _⟩

private theorem key_of_keyOrder_le {a b : PaidScan.Record}
    (h : PaidScan.keyOrder a ≤ PaidScan.keyOrder b) : a.key ≤ b.key := by
  cases ha : a.table <;> cases hb : b.table <;> simp [PaidScan.keyOrder, ha, hb] at h <;> omega

/-- The sorted scan returns the value of the matching table key to each
request. Table entries themselves leave their target wire unchanged. -/
theorem readBatch_table (m : ℕ) (records : Fin (2 ^ m) → PaidScan.Record)
    (target : Fin (2 ^ m) → Bool) (value : ℕ → Bool)
    (hexists : ∀ i, (records i).table = false →
      ∃ j, (records j).table = true ∧ (records j).key = (records i).key)
    (hvalue : ∀ i, (records i).table = true → (records i).value = value (records i).key)
    (i : Fin (2 ^ m)) :
    readBatch m records target i =
      Bool.xor (target i) (if (records i).table then false else value (records i).key) := by
  let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
  let sorted := fun j : ℕ => if hj : j < 2 ^ m then records (p ⟨j, hj⟩) else ⟨0, false, false⟩
  have hsorted (j : Fin (2 ^ m)) : sorted j.val = records (p j) := dite_eq_left j.isLt
  have h := (readBatch_schedule m records target i).1
  cases hi : (records i).table with
  | true => simpa only [hi, ite_true] using h
  | false =>
    obtain ⟨j, hj, hkey⟩ := hexists i hi
    let s := p.symm j
    let t := p.symm i
    have hps : p s = j := p.apply_symm_apply j
    have hpt : p t = i := p.apply_symm_apply i
    have horder (a b : Fin (2 ^ m)) (hab : a.val ≤ b.val) :
        PaidScan.keyOrder (records (p a)) ≤ PaidScan.keyOrder (records (p b)) :=
      readBatch_sorted m records a b hab
    have hst : s.val ≤ t.val := by
      by_contra hnot
      have ho := horder t s (by omega)
      rw [hpt, hps] at ho
      simp only [PaidScan.keyOrder, hj, hi, Bool.false_eq_true, ite_true, ite_false, hkey] at ho
      omega
    have hsk : sorted s.val = records j := (hsorted s).trans (congrArg records hps)
    have htk : sorted t.val = records i := (hsorted t).trans (congrArg records hpt)
    have hsegment (k : ℕ) (hlo : s.val ≤ k) (hhi : k ≤ t.val) :
        (sorted k).key = (sorted s.val).key := by
      have hk : k < 2 ^ m := lt_of_le_of_lt hhi t.isLt
      let q : Fin (2 ^ m) := ⟨k, hk⟩
      have hl := key_of_keyOrder_le (horder s q hlo)
      have hr := key_of_keyOrder_le (horder q t hhi)
      rw [hps] at hl
      rw [hpt] at hr
      rw [hsorted q, hsk]
      exact le_antisymm (hr.trans_eq hkey.symm) hl
    have hv (k : ℕ) (hk : (sorted k).table = true) : (sorted k).value = value (sorted k).key := by
      by_cases hb : k < 2 ^ m
      · simpa only [sorted, dite_eq_left hb] using hvalue (p ⟨k, hb⟩)
          (by simpa only [sorted, dite_eq_left hb] using hk)
      · simp [sorted, hb] at hk
    have hp := PaidScan.prefixBit_matches_table sorted value s.val t.val hst
      (by rw [hsk, hj]) hsegment hv
    rw [htk] at hp
    change readBatch m records target i =
      Bool.xor (target i) (if (records i).table then false else PaidScan.prefixBit sorted t.val) at h
    simpa only [hi, Bool.false_eq_true, ite_false, hp] using h

end ExplicitQLS.BitonicWords

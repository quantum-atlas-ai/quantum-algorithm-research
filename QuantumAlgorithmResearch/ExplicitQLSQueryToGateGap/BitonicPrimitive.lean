module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BitonicWords
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.WordPlacement

/-!

The entire emitted bitonic word follows the logged packet permutation
of the paid scan and swaps every payload wire at the same time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BitonicPrimitive

open BooleanSynthesis BitonicWords

/-- Decode the low packet bits that determine its sort key. -/
def sortKey (keyWidth : ℕ) (s : NetworkWire → Bool) (row : ℕ) : ℕ :=
  natPrefix (fun bit => s (.packet row bit)) keyWidth

/-- The source row after a conditional switch. -/
def sourceRow (p : ℕ × ℕ) (flag : Bool) (row : ℕ) : ℕ :=
  if flag then
    if row = p.1 then p.2 else if row = p.2 then p.1 else row
  else row

/-- The switch's key test uses the two addressed immutable key fields. -/
def switchFlag (keyWidth : ℕ) (p : ℕ × ℕ) (s : NetworkWire → Bool) : Bool :=
  decide (sortKey keyWidth s p.2 < sortKey keyWidth s p.1)

/-- Full Boolean semantics of a single clean logged comparator. -/
def switched (keyWidth payloadWidth : ℕ) (p : ℕ × ℕ) (instruction : ℕ)
    (s : NetworkWire → Bool) : NetworkWire → Bool :=
  let flag := switchFlag keyWidth p s
  fun q =>
    match q with
    | .packet row bit =>
      s (.packet (if bit < payloadWidth then sourceRow p flag row else row) bit)
    | .log i => if i = instruction then flag else s q
    | .scratch _ => s q

private theorem comparator_frame (keyWidth payloadWidth : ℕ) (p : ℕ × ℕ) (instruction : ℕ)
    (s : NetworkWire → Bool) (q : NetworkWire) (h : ∀ w, q ≠ placeWire p instruction w) :
    run (comparatorBlock keyWidth payloadWidth (p, instruction)) s q = s q := by
  have he : placeGate p instruction = WordPlacement.rename (placeWire p instruction) := by
    funext g
    cases g <;> rfl
  simp only [comparatorBlock, he]
  exact WordPlacement.rename_frame _ _ _ _ h

/-- The lowest layers of the compiler implement the complete packet switch
with its own flag and preserve every other wire. -/
theorem comparatorBlock_eval (keyWidth payloadWidth : ℕ) (p : ℕ × ℕ) (instruction : ℕ)
    (s : NetworkWire → Bool) (hne : p.1 ≠ p.2)
    (hclean : ∀ i, i ≤ keyWidth → s (.scratch i) = false)
    (hflag : s (.log instruction) = false) :
    run (comparatorBlock keyWidth payloadWidth (p, instruction)) s =
      switched keyWidth payloadWidth p instruction s := by
  have h (t : Wire) :=
    congrFun (placed_run p instruction hne s (comparatorWord keyWidth payloadWidth)) t
  have hlocal (t : Wire) := comparatorWord_eval (s ∘ placeWire p instruction) keyWidth payloadWidth
    (fun i hi => hclean i hi) hflag t
  have hs (t : Wire) := (h t).trans (hlocal t)
  funext q
  cases q with
  | scratch i => exact hs (.borrow i)
  | log i =>
    by_cases hi : i = instruction
    · subst i
      change run (comparatorBlock keyWidth payloadWidth (p, instruction)) s (.log instruction) =
        (if instruction = instruction then switchFlag keyWidth p s else s (.log instruction))
      rw [ite_eq_left rfl]
      exact hs .flag
    · rw [comparator_frame keyWidth payloadWidth p instruction s (.log i)
        (by intro w; cases w <;> simp [placeWire, hi])]
      simp [switched, hi]
  | packet row bit =>
    by_cases ha : row = p.1
    · subst row
      have he := hs (.right bit)
      change run (comparatorBlock keyWidth payloadWidth (p, instruction)) s (.packet p.1 bit) =
        (if switchFlag keyWidth p s && decide (bit < payloadWidth) then s (.packet p.2 bit)
          else s (.packet p.1 bit)) at he
      rw [he]
      cases hf : switchFlag keyWidth p s <;> by_cases hb : bit < payloadWidth <;>
        simp [switched, sourceRow, hf, hb]
    · by_cases hb : row = p.2
      · subst row
        have he := hs (.left bit)
        change run (comparatorBlock keyWidth payloadWidth (p, instruction)) s (.packet p.2 bit) =
          (if switchFlag keyWidth p s && decide (bit < payloadWidth) then s (.packet p.1 bit)
            else s (.packet p.2 bit)) at he
        rw [he]
        cases hf : switchFlag keyWidth p s <;> by_cases hc : bit < payloadWidth <;>
          simp [switched, sourceRow, hf, hc, ha]
      · rw [comparator_frame keyWidth payloadWidth p instruction s (.packet row bit)
          (by intro w; cases w <;> simp [placeWire, ha, hb])]
        simp [switched, sourceRow, ha, hb]

/-- A packet prefix depends only on the bits within the selected width. -/
theorem prefix_congr (w : ℕ) (f g : ℕ → Bool) (h : ∀ i < w, f i = g i) :
    natPrefix f w = natPrefix g w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [natPrefix, natPrefix, h w (by omega), ih (fun i hi => h i (by omega))]

private theorem sourceRow_swap {n : ℕ} (a b i : Fin n) (flag : Bool) :
    sourceRow (a.val, b.val) flag i.val =
      (if flag then (Equiv.swap a b i).val else i.val) := by
  cases flag with
  | false => rfl
  | true =>
    by_cases ha : i = a
    · subst i
      simp [sourceRow]
    · by_cases hb : i = b
      · subst i
        simp [sourceRow, show b.val ≠ a.val from fun h => ha (Fin.ext h)]
      · simp [sourceRow, Equiv.swap_apply_of_ne_of_ne ha hb,
          show i.val ≠ a.val from fun h => ha (Fin.ext h),
          show i.val ≠ b.val from fun h => hb (Fin.ext h)]

/-- The indexed comparator words for a bounded compare-exchange schedule. -/
def packetWord {n : ℕ} (keyWidth payloadWidth : ℕ)
    (word : List (Fin n × Fin n)) (start : ℕ) : List (Gate NetworkWire) :=
  ((word.map fun p => (p.1.val, p.2.val)).zipIdx start).flatMap (comparatorBlock keyWidth payloadWidth)

/-- The complete primitive word routes the bits of every packet exactly as
the paid comparator schedule. The borrow bits and all unused future log
bits are ready for the next comparator. -/
theorem packetWord_routes {n : ℕ} (keyWidth payloadWidth : ℕ) (hwidth : keyWidth ≤ payloadWidth)
    (word : List (Fin n × Fin n)) (hword : ∀ q ∈ word, q.1 ≠ q.2)
    (records : Fin n → PaidScan.Record) (reference s : NetworkWire → Bool)
    (p : Equiv.Perm (Fin n)) (start : ℕ)
    (hkey : ∀ i : Fin n, sortKey keyWidth reference i.val = PaidScan.keyOrder (records i))
    (hpack : ∀ (i : Fin n) b, b < payloadWidth → s (.packet i.val b) = reference (.packet (p i).val b))
    (hscratch : ∀ i ≤ keyWidth, s (.scratch i) = false)
    (hlog : ∀ i, start ≤ i → s (.log i) = false) :
    let out := run (packetWord keyWidth payloadWidth word start) s
    let q := (PaidScan.sortRecord records word p).1
    (∀ (i : Fin n) b, b < payloadWidth → out (.packet i.val b) = reference (.packet (q i).val b)) ∧
      (∀ i ≤ keyWidth, out (.scratch i) = false) ∧
      (∀ i, start + word.length ≤ i → out (.log i) = false) := by
  induction word generalizing s p start with
  | nil => exact ⟨hpack, hscratch, fun i h => hlog i (by simpa using h)⟩
  | cons cmp word ih =>
    rcases cmp with ⟨a, b⟩
    let addresses := (a.val, b.val)
    let flag := decide (PaidScan.keyOrder (records (p b)) < PaidScan.keyOrder (records (p a)))
    let p' := PaidScan.replayCmp p ((a, b), flag)
    have hne : a.val ≠ b.val := fun h => hword (a, b) List.mem_cons_self (Fin.ext h)
    let next := switched keyWidth payloadWidth addresses start s
    have hsort (i : Fin n) : sortKey keyWidth s i.val = PaidScan.keyOrder (records (p i)) := by
      rw [← hkey (p i)]
      exact prefix_congr _ _ _ (fun j hj => hpack i j (lt_of_lt_of_le hj hwidth))
    have hflag : switchFlag keyWidth addresses s = flag := by
      simp only [switchFlag, addresses, hsort, flag]
    have hs (i : Fin n) (j : ℕ) (hj : j < payloadWidth) :
        next (.packet i.val j) = reference (.packet (p' i).val j) := by
      simp only [next, switched, ite_eq_left hj, hflag, addresses, sourceRow_swap]
      unfold p' PaidScan.replayCmp
      cases flag
      · exact hpack i j hj
      · exact hpack (Equiv.swap a b i) j hj
    have hnextScratch : ∀ i ≤ keyWidth, next (.scratch i) = false := hscratch
    have hnextLog (i : ℕ) (hi : start + 1 ≤ i) : next (.log i) = false := by
      simp only [next, switched, ite_eq_right (show i ≠ start by omega)]
      exact hlog i (by omega)
    simp only [packetWord, List.map_cons, List.zipIdx_cons, List.flatMap_cons, run_append,
      PaidScan.sortRecord, List.length_cons,
      show start + (word.length + 1) = start + 1 + word.length by omega]
    rw [comparatorBlock_eval keyWidth payloadWidth (a.val, b.val) start s hne hscratch (hlog start le_rfl)]
    exact ih (fun q hq => hword q (List.mem_cons_of_mem _ hq)) next p' (start + 1)
      hs hnextScratch hnextLog

/-- Only an in-range packet wire at the designated bit is a lookup target. -/
def IsTarget (n bit : ℕ) : NetworkWire → Prop
  | .packet row i => row < n ∧ i = bit
  | _ => False

/-- Apply an XOR mask to target bits in their original packet positions. -/
def targetXor (n bit : ℕ) (mask : Fin n → Bool) (s : NetworkWire → Bool) : NetworkWire → Bool
  | .packet row j =>
    if h : row < n then
      if j = bit then Bool.xor (s (.packet row j)) (mask ⟨row, h⟩) else s (.packet row j)
    else s (.packet row j)
  | q => s q

private theorem targetXor_frame (n bit : ℕ) (mask : Fin n → Bool) (s : NetworkWire → Bool)
    (q : NetworkWire) (h : ¬IsTarget n bit q) : targetXor n bit mask s q = s q := by
  cases q with
  | packet row j =>
    by_cases hr : row < n
    · have hj : j ≠ bit := fun he => h ⟨hr, he⟩
      simp [targetXor, hr, hj]
    · simp [targetXor, hr]
  | _ => rfl

private theorem key_eq_of_target_agreement (n keyWidth bit : ℕ) (hbit : keyWidth ≤ bit)
    (s t : NetworkWire → Bool) (h : ∀ q, ¬IsTarget n bit q → s q = t q) (row : ℕ) :
    sortKey keyWidth s row = sortKey keyWidth t row := by
  apply prefix_congr
  intro j hj
  exact h (.packet row j) (fun he => (show j ≠ bit by omega) he.2)

private theorem switched_target_agreement (n keyWidth payloadWidth bit : ℕ) (hbit : keyWidth ≤ bit)
    (p : ℕ × ℕ) (hp₁ : p.1 < n) (hp₂ : p.2 < n) (start : ℕ)
    (s t : NetworkWire → Bool) (h : ∀ q, ¬IsTarget n bit q → s q = t q) :
    ∀ q, ¬IsTarget n bit q →
      switched keyWidth payloadWidth p start s q = switched keyWidth payloadWidth p start t q := by
  have hk := key_eq_of_target_agreement n keyWidth bit hbit s t h
  have hf : switchFlag keyWidth p s = switchFlag keyWidth p t := by
    simp only [switchFlag, hk]
  intro q hq
  cases q with
  | scratch i => exact h _ hq
  | log i =>
    simp only [switched, hf]
    rw [h _ hq]
  | packet row i =>
    simp only [switched, hf]
    by_cases hr : row < n
    · have hi : i ≠ bit := fun he => hq ⟨hr, he⟩
      exact h _ (fun he => hi he.2)
    · have ha : row ≠ p.1 := by omega
      have hb : row ≠ p.2 := by omega
      simp [sourceRow, ha, hb, h _ hq]

private theorem packetWord_target_agreement {n : ℕ} (keyWidth payloadWidth bit : ℕ)
    (hbit : keyWidth ≤ bit) (word : List (Fin n × Fin n)) (hword : ∀ q ∈ word, q.1 ≠ q.2)
    (start : ℕ) (s t : NetworkWire → Bool)
    (h : ∀ q, ¬IsTarget n bit q → s q = t q)
    (hs : ∀ i ≤ keyWidth, s (.scratch i) = false)
    (hl : ∀ i, start ≤ i → s (.log i) = false) :
    ∀ q, ¬IsTarget n bit q →
      run (packetWord keyWidth payloadWidth word start) s q =
        run (packetWord keyWidth payloadWidth word start) t q := by
  induction word generalizing start s t with
  | nil => exact h
  | cons cmp word ih =>
    rcases cmp with ⟨a, b⟩
    let p := (a.val, b.val)
    have hne : p.1 ≠ p.2 := fun he => hword (a, b) List.mem_cons_self (Fin.ext he)
    have ht (i : ℕ) (hi : i ≤ keyWidth) : t (.scratch i) = false := (h _ id).symm.trans (hs i hi)
    have htlog : t (.log start) = false := (h _ id).symm.trans (hl start le_rfl)
    simp only [packetWord, List.map_cons, List.zipIdx_cons, List.flatMap_cons, run_append]
    rw [comparatorBlock_eval keyWidth payloadWidth (a.val, b.val) start s hne hs (hl start le_rfl),
      comparatorBlock_eval keyWidth payloadWidth (a.val, b.val) start t hne ht htlog]
    exact ih (fun j hj => hword j (List.mem_cons_of_mem _ hj)) (start + 1)
      (switched keyWidth payloadWidth p start s) (switched keyWidth payloadWidth p start t)
      (switched_target_agreement n keyWidth payloadWidth bit hbit p a.isLt b.isLt start s t h) hs
      (fun i hi => by
        simp only [switched, ite_eq_right (show i ≠ start by omega)]
        exact hl i (by omega))

/-- A target mask commutes through the entire logged sorter by transport
along the same paid permutation. All log and borrowed bits agree. -/
theorem packetWord_mask {n : ℕ} (keyWidth payloadWidth bit : ℕ)
    (hkeyBit : keyWidth ≤ bit) (hpayloadBit : bit < payloadWidth)
    (word : List (Fin n × Fin n)) (hword : ∀ q ∈ word, q.1 ≠ q.2)
    (records : Fin n → PaidScan.Record) (start : ℕ) (s : NetworkWire → Bool) (mask : Fin n → Bool)
    (hkey : ∀ i : Fin n, sortKey keyWidth s i.val = PaidScan.keyOrder (records i))
    (hscratch : ∀ i ≤ keyWidth, s (.scratch i) = false)
    (hlog : ∀ i, start ≤ i → s (.log i) = false) :
    let p := (PaidScan.sortRecord records word (Equiv.refl _)).1
    run (packetWord keyWidth payloadWidth word start) (targetXor n bit mask s) =
      targetXor n bit (mask ∘ p) (run (packetWord keyWidth payloadWidth word start) s) := by
  let t := targetXor n bit mask s
  let p := (PaidScan.sortRecord records word (Equiv.refl _)).1
  have ht (q : NetworkWire) (hq : ¬IsTarget n bit q) : s q = t q :=
    (targetXor_frame n bit mask s q hq).symm
  have htt (i : Fin n) : sortKey keyWidth t i.val = PaidScan.keyOrder (records i) :=
    (key_eq_of_target_agreement n keyWidth bit hkeyBit s t ht i.val).symm.trans (hkey i)
  have hrs := (packetWord_routes keyWidth payloadWidth (by omega) word hword
    records s s (Equiv.refl _) start hkey (by intros; rfl) hscratch hlog).1
  have hrt := (packetWord_routes keyWidth payloadWidth (by omega) word hword
    records t t (Equiv.refl _) start htt (by intros; rfl) hscratch hlog).1
  have hframe := packetWord_target_agreement keyWidth payloadWidth bit hkeyBit word hword
    start s t ht hscratch hlog
  funext q
  change run (packetWord keyWidth payloadWidth word start) t q =
    targetXor n bit (mask ∘ p) (run (packetWord keyWidth payloadWidth word start) s) q
  by_cases hq : IsTarget n bit q
  · cases q with
    | packet row j =>
      obtain ⟨hr, hj⟩ := hq
      subst j
      let i : Fin n := ⟨row, hr⟩
      have he₁ := hrt i bit hpayloadBit
      have he₂ := hrs i bit hpayloadBit
      change _ = t (.packet (p i).val bit) at he₁
      change run (packetWord keyWidth payloadWidth word start) s (.packet row bit) =
        s (.packet (p i).val bit) at he₂
      rw [he₁]
      simp only [targetXor, t, dite_eq_left hr, ite_true, dite_eq_left (p i).isLt, he₂, Function.comp_apply]
      rfl
    | _ => exact False.elim hq
  · rw [targetXor_frame _ _ _ _ _ hq]
    exact (hframe q hq).symm

end ExplicitQLS.BitonicPrimitive

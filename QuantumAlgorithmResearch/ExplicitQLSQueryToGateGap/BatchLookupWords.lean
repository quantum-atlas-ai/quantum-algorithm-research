module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BitonicPrimitive
public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.ScanWords

/-!

The sorter, the prefix scan and the inverse sorter act on the same packet
wires. The target is routed back along the actual logged permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BatchLookupWords

open BooleanSynthesis BitonicWords BitonicPrimitive WordPlacement

/-- Scan-only workspace, disjoint from the sorted packet and log wires. -/
inductive ScanAux where
  | carry (row : ℕ)
  | equal (bit : ℕ)
  | difference
  | control
  deriving DecidableEq

/-- The two words share packet wires but own distinct work bits. -/
abbrev Wire := NetworkWire ⊕ ScanAux

/-- Map key positions around the reserved packet value and target fields. -/
def keyBit (w i : ℕ) : ℕ :=
  if i < w then i + 1 else i + 3

/-- Place table bit, key, value and target on the sorter packet, in that order. -/
def scanPlace (w : ℕ) : ScanWords.Wire → Wire
  | .key row i => .inl (.packet row (keyBit w i))
  | .table row => .inl (.packet row 0)
  | .value row => .inl (.packet row (w + 1))
  | .target row => .inl (.packet row (w + 2))
  | .carry row => .inr (.carry row)
  | .equal i => .inr (.equal i)
  | .difference => .inr .difference
  | .control => .inr .control

/-- In-width key bits occupy packet positions immediately after the tag. -/
theorem scanPlace_key (w row bit : ℕ) (h : bit < w) :
    scanPlace w (.key row bit) = .inl (.packet row (bit + 1)) := by
  simp [scanPlace, keyBit, h]

private theorem keyBit_ne (w i : ℕ) :
    keyBit w i ≠ 0 ∧ keyBit w i ≠ w + 1 ∧ keyBit w i ≠ w + 2 := by
  unfold keyBit
  split <;> omega

private theorem keyBit_injective (w : ℕ) : Function.Injective (keyBit w) := by
  intro a b h
  unfold keyBit at h
  by_cases ha : a < w <;> by_cases hb : b < w <;> simp [ha, hb] at h <;> omega

/-- The shared wire placement has no aliases. -/
theorem scanPlace_injective (w : ℕ) : Function.Injective (scanPlace w) := by
  have hz (i : ℕ) := (keyBit_ne w i).1
  have hv (i : ℕ) := (keyBit_ne w i).2.1
  have ht (i : ℕ) := (keyBit_ne w i).2.2
  intro a b h
  cases a <;> cases b <;>
    simp_all [scanPlace, (keyBit_injective w).eq_iff, Ne.symm]

/-- Convert the request tag used in comparison to the scan's table polarity. -/
def tagWord (n : ℕ) : List (Gate Wire) :=
  (List.range n).map fun i => .x (.inl (.packet i 0))

/-- Scan the routed packets and restore the sorter's tag convention. -/
def scanMiddle (w n : ℕ) : List (Gate Wire) :=
  tagWord n ++ (ScanWords.compileScan w n).map (rename (scanPlace w)) ++ tagWord n

/-- The global word sorts, scans with shared wires, then undoes the sorter. -/
def lookupWord (m w : ℕ) : List (Gate Wire) :=
  let front := (compileSort m (w + 1) (w + 3)).map (rename Sum.inl)
  front ++ scanMiddle w (2 ^ m) ++ front.reverse

/-- The complete circuit length is obtained from the actual sorter, both
tag traversals and the actual compiled scan. -/
theorem lookupWord_count (m w : ℕ) :
    (lookupWord m w).length ≤
      m * (m + 1) * 2 ^ (m - 1) * (10 * (w + 1) + 1 + 3 * (w + 3)) +
        2 * 2 ^ m + 3 * 2 ^ m * (14 * w + 8) := by
  have hs := compileSort_roundtrip_count m (w + 1) (w + 3)
  simp only [List.length_append, List.length_reverse, ← Nat.two_mul] at hs
  simp only [lookupWord, scanMiddle, tagWord, List.length_append, List.length_map, List.length_range,
    List.length_reverse]
  have hb := ScanWords.compileScan_count w (2 ^ m)
  omega

/-- Decode the original stored request tag, address and table bit. -/
def recordOf (w : ℕ) (s : Wire → Bool) (row : ℕ) : PaidScan.Record :=
  ⟨natPrefix (fun i => s (.inl (.packet row (i + 1)))) w,
    !s (.inl (.packet row 0)), s (.inl (.packet row (w + 1)))⟩

private theorem natPrefix_shift (w : ℕ) (f : ℕ → Bool) :
    natPrefix f (w + 1) = 2 * natPrefix (fun i => f (i + 1)) w + if f 0 then 1 else 0 := by
  induction w with
  | zero => simp [natPrefix]
  | succ w ih =>
    rw [show natPrefix f (w + 1 + 1) =
      natPrefix f (w + 1) + (if f (w + 1) then 2 ^ (w + 1) else 0) from rfl, ih]
    change _ = 2 * (natPrefix (fun i => f (i + 1)) w +
      (if f (w + 1) then 2 ^ w else 0)) + (if f 0 then 1 else 0)
    rw [pow_succ]
    cases f (w + 1) <;> simp
    omega

private theorem recordOf_key (w : ℕ) (s : Wire → Bool) (row : ℕ) :
    sortKey (w + 1) (s ∘ Sum.inl) row = PaidScan.keyOrder (recordOf w s row) := by
  unfold sortKey PaidScan.keyOrder recordOf
  simp only [natPrefix_shift, Function.comp_apply]
  cases s (.inl (.packet row 0)) <;> rfl

private theorem sortWord_eq (m w : ℕ) :
    compileSort m (w + 1) (w + 3) = packetWord (w + 1) (w + 3) (comparators m) 0 := by
  simp [packetWord, comparators_addresses, compileSort]

private theorem comparators_distinct (m : ℕ) :
    ∀ q ∈ comparators m, q.1 ≠ q.2 := by
  intro q hq he
  have hq' : (q.1.val, q.2.val) ∈ sortNetwork m := by
    rw [← comparators_addresses]
    exact List.mem_map_of_mem hq
  exact (network_positions m _ hq').2.2 (congrArg Fin.val he)

open scoped Classical in
private noncomputable def tagState (n : ℕ) (s : Wire → Bool) (q : Wire) : Bool :=
  if ∃ i < n, q = .inl (.packet i 0) then !(s q) else s q

private theorem tagWord_eval (n : ℕ) (s : Wire → Bool) : run (tagWord n) s = tagState n s := by
  classical
  induction n with
  | zero => funext q; simp [tagWord, run, tagState]
  | succ n ih =>
    have hword : tagWord (n + 1) = tagWord n ++ [.x (.inl (.packet n 0))] := by
      simp [tagWord, List.range_succ]
    rw [hword, run_append, ih]
    funext q
    by_cases hq : q = .inl (.packet n 0)
    · subst q
      simp [run, step, tagState]
    · have he : (∃ i < n + 1, q = .inl (.packet i 0)) ↔ ∃ i < n, q = .inl (.packet i 0) := by
        constructor
        · rintro ⟨i, hi, e⟩
          have hi' : i < n := by
            by_contra hnot
            have hr : i = n := by omega
            exact hq (hr ▸ e)
          exact ⟨i, hi', e⟩
        · rintro ⟨i, hi, e⟩
          exact ⟨i, by omega, e⟩
      simp only [run, List.foldl_cons, List.foldl_nil, step, Function.update_of_ne hq, tagState, he]

private theorem tagState_involutive (n : ℕ) (s : Wire → Bool) :
    tagState n (tagState n s) = s := by
  classical
  funext q
  by_cases h : ∃ i < n, q = .inl (.packet i 0) <;> simp [tagState, h]

private theorem scanned_records (w n : ℕ) (s : Wire → Bool) (row : ℕ) (hr : row < n) :
    ScanWords.records w (tagState n s ∘ scanPlace w) row = recordOf w s row := by
  have hkey : natPrefix (fun i => (tagState n s ∘ scanPlace w) (.key row i)) w =
      natPrefix (fun i => s (.inl (.packet row (i + 1)))) w := by
    have h (i : ℕ) (hi : i < w) :
        (tagState n s ∘ scanPlace w) (.key row i) = s (.inl (.packet row (i + 1))) := by
      simp [scanPlace, keyBit, hi, tagState]
    exact prefix_congr w _ _ h
  rw [ScanWords.records, recordOf, hkey]
  simp [Function.comp_apply, scanPlace, tagState, hr]

/-- XOR into the shared target column without changing any other wire. -/
def targetUpdate (w n : ℕ) (mask : Fin n → Bool) (s : Wire → Bool) : Wire → Bool
  | .inl q => targetXor n (w + 2) mask (s ∘ Sum.inl) q
  | .inr q => s (.inr q)

private theorem targetUpdate_frame (w n : ℕ) (mask : Fin n → Bool) (s : Wire → Bool)
    (q : Wire) (h : ∀ i : Fin n, q ≠ scanPlace w (.target i.val)) : targetUpdate w n mask s q = s q := by
  cases q with
  | inr q => rfl
  | inl q =>
    cases q with
    | packet row i =>
      by_cases hr : row < n
      · have hi : i ≠ w + 2 := fun he => h ⟨row, hr⟩ (he ▸ rfl)
        simp [targetUpdate, targetXor, hr, hi]
      · simp [targetUpdate, targetXor, hr]
    | _ => rfl

private theorem targetUpdate_local (w n : ℕ) (mask : Fin n → Bool) (s t : Wire → Bool)
    (q : Wire) (hq : s q = t q) : targetUpdate w n mask s q = targetUpdate w n mask t q := by
  cases q with
  | inr q => exact hq
  | inl q =>
    cases q with
    | packet row i =>
      by_cases hr : row < n <;> simp [targetUpdate, targetXor, hr, hq]
    | _ => exact hq

private theorem tagState_commutes (w n : ℕ) (mask : Fin n → Bool) (s : Wire → Bool) :
    tagState n (targetUpdate w n mask s) = targetUpdate w n mask (tagState n s) := by
  classical
  funext q
  by_cases h : ∃ i < n, q = .inl (.packet i 0)
  · obtain ⟨i, hi, rfl⟩ := h
    have hne : ∀ j : Fin n, (Sum.inl (.packet i 0) : Wire) ≠ scanPlace w (.target j.val) := by
      simp [scanPlace]
    have ht : ∃ j < n, (Sum.inl (.packet i 0) : Wire) = .inl (.packet j 0) := ⟨i, hi, rfl⟩
    rw [targetUpdate_frame _ _ _ _ _ hne]
    simp only [tagState, ite_eq_left ht, targetUpdate_frame _ _ _ _ _ hne]
  · rw [show tagState n (targetUpdate w n mask s) q = targetUpdate w n mask s q by simp [tagState, h]]
    exact targetUpdate_local _ _ _ _ _ _ (by simp [tagState, h])

private def scanMask (w n : ℕ) (s : Wire → Bool) (i : Fin n) : Bool :=
  if (recordOf w s i).table then false else PaidScan.prefixBit (recordOf w s) i

private theorem scanMiddle_eval (w n : ℕ) (s : Wire → Bool) (haux : ∀ q, s (.inr q) = false) :
    run (scanMiddle w n) s = targetUpdate w n (scanMask w n s) s := by
  let tagged := tagState n s
  let word := ScanWords.compileScan w n
  let out := run (word.map (rename (scanPlace w))) tagged
  let mask := scanMask w n s
  have htaux (q : ScanAux) : tagged (.inr q) = false := by simp [tagged, tagState, haux]
  have hc : ScanWords.Clean (tagged ∘ scanPlace w) :=
    ⟨fun i => htaux (.equal i), htaux .difference, htaux .control⟩
  have hmapped := rename_run (scanPlace w) (scanPlace_injective w) word tagged
  rw [show word = ScanWords.compileScan w n from rfl, ScanWords.compileScan_eval w n _ hc
      (fun i => htaux (.carry i))] at hmapped
  have hscan : out = targetUpdate w n mask tagged := by
    funext q
    by_cases hq : ∃ a, scanPlace w a = q
    · obtain ⟨a, rfl⟩ := hq
      have he := congrFun hmapped a
      change out (scanPlace w a) = _ at he
      rw [he]
      cases a with
      | key row i =>
        have hne : ∀ j : Fin n, scanPlace w (.key row i) ≠ scanPlace w (.target j.val) :=
          fun j h => ScanWords.Wire.noConfusion (scanPlace_injective w h)
        rw [targetUpdate_frame _ _ _ _ _ hne]
        rfl
      | table row =>
        have hne : ∀ j : Fin n, scanPlace w (.table row) ≠ scanPlace w (.target j.val) :=
          fun j h => ScanWords.Wire.noConfusion (scanPlace_injective w h)
        rw [targetUpdate_frame _ _ _ _ _ hne]
        rfl
      | value row =>
        have hne : ∀ j : Fin n, scanPlace w (.value row) ≠ scanPlace w (.target j.val) :=
          fun j h => ScanWords.Wire.noConfusion (scanPlace_injective w h)
        rw [targetUpdate_frame _ _ _ _ _ hne]
        rfl
      | carry row => exact (htaux (.carry row)).symm
      | equal i => rfl
      | difference => rfl
      | control => rfl
      | target row =>
        by_cases hr : row < n
        · have hrec := scanned_records w n s row hr
          have hprefix := PaidScan.prefixBit_congr (ScanWords.records w (tagged ∘ scanPlace w))
            (recordOf w s) row (fun j hj => scanned_records w n s j (by omega))
          have htab : (tagged ∘ scanPlace w) (.table row) = (recordOf w s row).table :=
            congrArg PaidScan.Record.table hrec
          simp only [ScanWords.writeIO, htab, hprefix, scanPlace, targetUpdate, targetXor, hr, true_and,
            dite_eq_left, ite_true, Function.comp_apply, mask, scanMask]
          cases (recordOf w s row).table <;> rfl
        · simp [ScanWords.writeIO, scanPlace, targetUpdate, targetXor, hr]
    · have hout : out q = tagged q :=
        rename_frame (scanPlace w) word tagged q (fun a he => hq ⟨a, he.symm⟩)
      rw [hout, targetUpdate_frame _ _ _ _ _ (fun i he => hq ⟨.target i.val, he.symm⟩)]
  rw [scanMiddle, run_append, run_append, tagWord_eval, tagWord_eval]
  change tagState n out = _
  rw [hscan, tagState_commutes, tagState_involutive]

private theorem liftSorter_mask (m w : ℕ) (s : Wire → Bool) (mask : Fin (2 ^ m) → Bool)
    (hscratch : ∀ i ≤ w + 1, s (.inl (.scratch i)) = false)
    (hlog : ∀ i, s (.inl (.log i)) = false) :
    let front := (compileSort m (w + 1) (w + 3)).map (rename Sum.inl)
    let records := fun i : Fin (2 ^ m) => recordOf w s i
    let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
    run front (targetUpdate w (2 ^ m) mask s) =
      targetUpdate w (2 ^ m) (mask ∘ p) (run front s) := by
  let word := compileSort m (w + 1) (w + 3)
  let front := word.map (rename (Sum.inl : NetworkWire → Wire))
  let s' := targetUpdate w (2 ^ m) mask s
  let records := fun i : Fin (2 ^ m) => recordOf w s i
  let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
  have hleft := rename_run (Sum.inl : NetworkWire → Wire) Sum.inl_injective word s'
  have hright := rename_run (Sum.inl : NetworkWire → Wire) Sum.inl_injective word s
  have h := packetWord_mask (w + 1) (w + 3) (w + 2) (by omega) (by omega) (comparators m)
    (comparators_distinct m) records 0 (s ∘ Sum.inl) mask (fun q => recordOf_key w s q) hscratch
    (fun q _ => hlog q)
  change run (packetWord (w + 1) (w + 3) (comparators m) 0) (s' ∘ Sum.inl) =
    targetXor (2 ^ m) (w + 2) (mask ∘ p) (run (packetWord (w + 1) (w + 3) (comparators m) 0)
      (s ∘ Sum.inl)) at h
  rw [← sortWord_eq m w] at h
  funext q
  cases q with
  | inl q =>
    exact (congrFun hleft q).trans ((congrFun h q).trans (by
      change targetXor (2 ^ m) (w + 2) (mask ∘ p) (run word (s ∘ Sum.inl)) q =
        targetXor (2 ^ m) (w + 2) (mask ∘ p) (run front s ∘ Sum.inl) q
      rw [hright]))
  | inr q =>
    change run front s' (.inr q) = run front s (.inr q)
    rw [rename_frame _ word s' _ (by simp), rename_frame _ word s _ (by simp)]
    rfl

private theorem sorter_records (m w : ℕ) (s : Wire → Bool)
    (hscratch : ∀ i ≤ w + 1, s (.inl (.scratch i)) = false)
    (hlog : ∀ i, s (.inl (.log i)) = false) :
    let front := (compileSort m (w + 1) (w + 3)).map (rename Sum.inl)
    let records := fun i : Fin (2 ^ m) => recordOf w s i
    let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
    ∀ i : Fin (2 ^ m), recordOf w (run front s) i = records (p i) := by
  let word := compileSort m (w + 1) (w + 3)
  let front := word.map (rename (Sum.inl : NetworkWire → Wire))
  let records := fun i : Fin (2 ^ m) => recordOf w s i
  let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
  have h := (packetWord_routes (w + 1) (w + 3) (by omega) (comparators m) (comparators_distinct m)
    records (s ∘ Sum.inl) (s ∘ Sum.inl) (Equiv.refl _) 0 (fun i => recordOf_key w s i)
    (by intros; rfl) hscratch (fun i _ => hlog i)).1
  rw [← sortWord_eq m w, ← rename_run (Sum.inl : NetworkWire → Wire) Sum.inl_injective word s] at h
  change ∀ i : Fin (2 ^ m), recordOf w (run front s) i = records (p i)
  intro i
  have hk : (recordOf w (run front s) i).key = (records (p i)).key :=
    prefix_congr _ _ _ (fun j hj => h i (j + 1) (by omega))
  have htag : (recordOf w (run front s) i).table = (records (p i)).table :=
    congrArg Bool.not (h i 0 (by omega))
  have hv : (recordOf w (run front s) i).value = (records (p i)).value := h i (w + 1) (by omega)
  cases h₁ : recordOf w (run front s) i with
  | mk a b c =>
    cases h₂ : records (p i) with
    | mk d e f =>
      rw [h₁, h₂] at hk htag hv
      cases hk
      cases htag
      cases hv
      rfl

/-- The same emitted fixed-gate word performs the batch lookup, restores
the original packet order and erases every workspace bit. -/
theorem lookupWord_eval (m w : ℕ) (s : Wire → Bool) (value : ℕ → Bool)
    (hscratch : ∀ i ≤ w + 1, s (.inl (.scratch i)) = false)
    (hlog : ∀ i, s (.inl (.log i)) = false) (haux : ∀ q, s (.inr q) = false)
    (hcover : ∀ i : Fin (2 ^ m), (recordOf w s i).table = false →
      ∃ j : Fin (2 ^ m), (recordOf w s j).table = true ∧ (recordOf w s j).key = (recordOf w s i).key)
    (hvalue : ∀ i : Fin (2 ^ m), (recordOf w s i).table = true →
      (recordOf w s i).value = value (recordOf w s i).key) :
    run (lookupWord m w) s = targetUpdate w (2 ^ m)
      (fun i => if (recordOf w s i).table then false else value (recordOf w s i).key) s := by
  let n := (2 : ℕ) ^ m
  let word := compileSort m (w + 1) (w + 3)
  let front := word.map (rename (Sum.inl : NetworkWire → Wire))
  let records := fun i : Fin n => recordOf w s i
  let p := (PaidScan.sortRecord records (comparators m) (Equiv.refl _)).1
  let mask := fun i : Fin n => if (records i).table then false else value (records i).key
  let sorted := fun j : ℕ => if hj : j < n then records (p ⟨j, hj⟩) else ⟨0, false, false⟩
  have hr : ∀ j : Fin n, recordOf w (run front s) j = records (p j) :=
    sorter_records m w s hscratch hlog
  have hpref (i : Fin n) :
      PaidScan.prefixBit (recordOf w (run front s)) i = PaidScan.prefixBit sorted i := by
    apply PaidScan.prefixBit_congr
    intro j hj
    have hj' : j < n := lt_of_le_of_lt hj i.isLt
    change _ = (if h : j < n then records (p ⟨j, h⟩) else ⟨0, false, false⟩)
    rw [dite_eq_left hj']
    exact hr ⟨j, hj'⟩
  have hmask : scanMask w n (run front s) = mask ∘ p := by
    funext j
    have ha := (readBatch_schedule m records (fun _ => false) (p j)).1
    have hb := readBatch_table m records (fun _ => false) value hcover hvalue (p j)
    have he := ha.symm.trans hb
    change Bool.xor false (if (records (p j)).table then false
      else PaidScan.prefixBit sorted (p.symm (p j)).val) = Bool.xor false (mask (p j)) at he
    simp only [Bool.false_xor, Equiv.symm_apply_apply] at he
    simpa only [scanMask, Function.comp_apply, hr j, hpref j] using he
  have hsaux (q : ScanAux) : run front s (.inr q) = false :=
    (rename_frame (Sum.inl : NetworkWire → Wire) word s (.inr q) (by simp)).trans (haux q)
  rw [lookupWord, run_append, run_append, scanMiddle_eval w n _ hsaux, hmask,
    ← liftSorter_mask m w s mask hscratch hlog, run_reverse]

end ExplicitQLS.BatchLookupWords

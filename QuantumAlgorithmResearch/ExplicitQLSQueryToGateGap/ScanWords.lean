module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BooleanSynthesis
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.Tactic.FinCases

/-!

Fixed reversible gates for the paid scan, with the address equality
computed from the packet key wires and erased after each carry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.ScanWords

open BooleanSynthesis

/-- Packet, user target, transported payload, and reusable scan work wires. -/
inductive Wire where
  | key (row bit : ℕ)
  | table (row : ℕ)
  | value (row : ℕ)
  | carry (row : ℕ)
  | target (row : ℕ)
  | equal (bit : ℕ)
  | difference
  | control
  deriving DecidableEq

/-- Compute one equality-prefix bit, erasing the temporary difference bit. -/
def equalityCell (a b i : ℕ) : List (Gate Wire) :=
  [.x .difference, .cnot (.key a i) .difference, .cnot (.key b i) .difference,
    .toffoli (.equal i) .difference (.equal (i + 1)),
    .cnot (.key b i) .difference, .cnot (.key a i) .difference, .x .difference]

/-- The equality cell flips exactly its next prefix bit and preserves both
key bits and the reusable difference bit. -/
theorem equalityCell_eval (a b i : ℕ) (s : Wire → Bool) (h : s .difference = false) :
    run (equalityCell a b i) s = Function.update s (.equal (i + 1))
      (Bool.xor (s (.equal (i + 1))) (s (.equal i) && (s (.key a i) == s (.key b i)))) := by
  funext w
  by_cases hw : w = Wire.equal (i + 1)
  · subst w
    cases ha : s (.key a i) <;> cases hb : s (.key b i) <;>
      cases he : s (.equal i) <;> cases hd : s (.equal (i + 1)) <;>
      simp [equalityCell, run, step, h, ha, hb, he, hd]
  · by_cases hd : w = Wire.difference
    · subst w
      cases ha : s (.key a i) <;> cases hb : s (.key b i) <;>
        simp [equalityCell, run, step, h, ha, hb]
    · simp [equalityCell, run, step, Function.update_of_ne, hw, hd]

/-- The equality of the lowest `w` key bits. -/
def keysEqual (s : Wire → Bool) (a b : ℕ) : ℕ → Bool
  | 0 => true
  | w + 1 => keysEqual s a b w && (s (.key a w) == s (.key b w))

/-- The prepared equality word seeds equality at zero and processes every
key position in increasing order. -/
def equalityWord (a b w : ℕ) : List (Gate Wire) :=
  .x (.equal 0) :: (List.range w).flatMap (equalityCell a b)

/-- The emitted equality word has exactly one initialization gate and
seven fixed gates per key bit. -/
theorem equalityWord_count (a b w : ℕ) : (equalityWord a b w).length = 7 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [equalityWord, List.range_succ, List.flatMap_append, List.length_cons, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, equalityCell, List.length_cons,
      List.length_nil, Nat.zero_add] at *
    have h : ((List.range w).flatMap (equalityCell a b)).length = 7 * w := by
      simp only [equalityWord, List.length_cons] at ih
      omega
    rw [h]
    omega

/-- The equality word installs every prefix result and leaves all other
wires intact. It needs zeroed equality and difference work wires. -/
theorem equalityWord_eval (a b w : ℕ) (s : Wire → Bool) (he : ∀ i, s (.equal i) = false)
    (hd : s .difference = false) (q : Wire) :
    run (equalityWord a b w) s q =
      match q with
      | .equal i => if i ≤ w then keysEqual s a b i else false
      | _ => s q := by
  induction w generalizing q with
  | zero =>
    cases q with
    | equal i => cases i <;> simp [equalityWord, keysEqual, run, step, he]
    | _ => simp [equalityWord, run, step]
  | succ w ih =>
    have hword : equalityWord a b (w + 1) = equalityWord a b w ++ equalityCell a b w := by
      simp [equalityWord, List.range_succ]
    rw [hword, run_append, equalityCell_eval a b w _ (by simpa only [ih] using hd)]
    have hnew : (run (equalityWord a b w) s) (.equal (w + 1)) = false := by
      simp [ih]
    have hold : (run (equalityWord a b w) s) (.equal w) = keysEqual s a b w := by
      simp [ih]
    have hleft : (run (equalityWord a b w) s) (.key a w) = s (.key a w) := ih _
    have hright : (run (equalityWord a b w) s) (.key b w) = s (.key b w) := ih _
    rw [hnew, hold, hleft, hright, Bool.false_xor, ← keysEqual]
    by_cases hq : q = Wire.equal (w + 1)
    · subst q
      simp
    · rw [Function.update_of_ne hq, ih]
      cases q with
      | equal i =>
        have h : i ≤ w + 1 ↔ i ≤ w := by
          have hne : i ≠ w + 1 := fun he => hq (congrArg Wire.equal he)
          omega
        change (if i ≤ w then _ else false) = (if i ≤ w + 1 then _ else false)
        simp only [h]
      | _ => rfl

/-- A wire is used by a primitive when it is a control or its target. -/
def uses {W : Type} (g : Gate W) (q : W) : Prop :=
  match g with
  | .x t => q = t
  | .cnot c t => q = c ∨ q = t
  | .toffoli c d t => q = c ∨ q = d ∨ q = t

/-- Updating an untouched wire commutes with executing a primitive. -/
private theorem step_update {W : Type} [DecidableEq W] (g : Gate W) (q : W) (h : ¬uses g q)
    (s : W → Bool) (v : Bool) :
    step g (Function.update s q v) = Function.update (step g s) q v := by
  cases g with
  | x t =>
    have ht : t ≠ q := Ne.symm h
    simp only [step, Function.update_of_ne ht, Function.update_comm ht]
  | cnot c t =>
    have hc : c ≠ q := fun h' => h (Or.inl h'.symm)
    have ht : t ≠ q := fun h' => h (Or.inr h'.symm)
    by_cases hct : c = t
    · simp [step, hct]
    · simp only [step, hct, ite_false, Function.update_of_ne hc, Function.update_of_ne ht,
        Function.update_comm ht]
  | toffoli c d t =>
    have hc : c ≠ q := fun h' => h (Or.inl h'.symm)
    have hd : d ≠ q := fun h' => h (Or.inr (Or.inl h'.symm))
    have ht : t ≠ q := fun h' => h (Or.inr (Or.inr h'.symm))
    by_cases hct : c = t ∨ d = t
    · simp [step, hct]
    · simp only [step, hct, ite_false, Function.update_of_ne hc, Function.update_of_ne hd,
        Function.update_of_ne ht, Function.update_comm ht]

/-- A sequence of gates disjoint from a wire commutes with updating it. -/
private theorem run_update {W : Type} [DecidableEq W] (word : List (Gate W)) (q : W)
    (h : ∀ g ∈ word, ¬uses g q) (s : W → Bool) (v : Bool) :
    run word (Function.update s q v) = Function.update (run word s) q v := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    have hg := h g List.mem_cons_self
    have hw : ∀ g' ∈ word, ¬uses g' q := fun g' hg' => h _ (List.mem_cons_of_mem _ hg')
    change run word (step g (Function.update s q v)) = Function.update (run word (step g s)) q v
    rw [step_update g q hg, ih hw]

/-- Key-comparison work has no gate on any payload carry wire. -/
private theorem equalityWord_avoids_carry (a b w j : ℕ) (g : Gate Wire)
    (hg : g ∈ equalityWord a b w) : ¬uses g (.carry j) := by
  rcases List.mem_cons.mp hg with he | he
  · subst g
    simp [uses]
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    simp only [equalityCell, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [uses]

/-- Scratch initialized once and reused across all scan instructions. -/
def Clean (s : Wire → Bool) : Prop :=
  (∀ i, s (.equal i) = false) ∧ s .difference = false ∧ s .control = false

/-- When a packet is a request, conditionally copy the preceding carry
using the already computed key-equality bit. -/
def predecessorWord (a b w : ℕ) : List (Gate Wire) :=
  [.x (.table b), .toffoli (.table b) (.equal w) .control,
    .toffoli .control (.carry a) (.carry b),
    .toffoli (.table b) (.equal w) .control, .x (.table b)]

/-- The temporary conjunction is restored and only the new carry can change. -/
theorem predecessorWord_eval (a b w : ℕ) (hab : a ≠ b) (s : Wire → Bool)
    (hc : s .control = false) :
    run (predecessorWord a b w) s = Function.update s (.carry b)
      (Bool.xor (s (.carry b)) (if s (.table b) then false else s (.equal w) && s (.carry a))) := by
  funext q
  by_cases hq : q = Wire.carry b
  · subst q
    cases ht : s (.table b) <;> cases he : s (.equal w) <;>
      cases ha : s (.carry a) <;> cases hb : s (.carry b) <;>
      simp [predecessorWord, run, step, hc, hab, ht, he, ha, hb]
  · by_cases ht : q = Wire.table b
    · subst q
      simp [predecessorWord, run, step, hab]
    · by_cases hc' : q = Wire.control
      · subst q
        cases ht' : s (.table b) <;> cases he : s (.equal w) <;>
          simp [predecessorWord, run, step, hc, hab, ht', he]
      · simp [predecessorWord, run, step, Function.update_of_ne, hq, ht, hc', hab]

/-- Coherently copy an installed table bit into its own carry. -/
def tableWord (i : ℕ) : List (Gate Wire) :=
  [.toffoli (.table i) (.value i) (.carry i)]

/-- The complete scanned carry computes and uncomputes the comparison on
the actual key wires, with separate installed-table and continuation paths. -/
def carryWord (w : ℕ) : ℕ → List (Gate Wire)
  | 0 => tableWord 0
  | i + 1 =>
    let eq := equalityWord i (i + 1) w
    eq ++ tableWord (i + 1) ++ predecessorWord i (i + 1) w ++ eq.reverse

/-- Coherently XOR a carry into its request's target. -/
def readWord (i : ℕ) : List (Gate Wire) :=
  [.x (.table i), .toffoli (.table i) (.carry i) (.target i), .x (.table i)]

/-- Reading a target preserves the key, table, carry, and work wires. -/
theorem readWord_eval (i : ℕ) (s : Wire → Bool) :
    run (readWord i) s = Function.update s (.target i)
      (Bool.xor (s (.target i)) (if s (.table i) then false else s (.carry i))) := by
  funext q
  by_cases hq : q = Wire.target i
  · subst q
    cases ht : s (.table i) <;> simp [readWord, run, step, ht]
  · by_cases ht : q = Wire.table i
    · subst q
      simp [readWord, run, step]
    · simp [readWord, run, step, Function.update_of_ne, hq, ht]

/-- A synthesized carry implements the local scan transition and restores
every scratch wire before the next instruction. -/
theorem carryWord_eval (w i : ℕ) (s : Wire → Bool) (hs : Clean s) :
    run (carryWord w i) s = Function.update s (.carry i)
      (Bool.xor (s (.carry i)) (if s (.table i) then s (.value i) else
        match i with
        | 0 => false
        | j + 1 => keysEqual s j (j + 1) w && s (.carry j))) := by
  cases i with
  | zero =>
    cases h : s (.table 0) <;> simp [carryWord, tableWord, run, step, h]
  | succ j =>
    let e := equalityWord j (j + 1) w
    let st := run e s
    let c := Wire.carry (j + 1)
    let first := Bool.xor (st c) (st (.table (j + 1)) && st (.value (j + 1)))
    have htable : run (tableWord (j + 1)) st = Function.update st c first := rfl
    have hcontrol : (Function.update st c first) .control = false := by
      rw [Function.update_of_ne (by simp [c] : Wire.control ≠ c)]
      exact (equalityWord_eval j (j + 1) w s hs.1 hs.2.1 .control).trans hs.2.2
    have hneq : j ≠ j + 1 := by omega
    have havoid (g : Gate Wire) (hg : g ∈ e.reverse) : ¬uses g c :=
      equalityWord_avoids_carry _ _ _ _ _ (List.mem_reverse.mp hg)
    simp only [carryWord, run_append]
    change run e.reverse (run (predecessorWord j (j + 1) w) (run (tableWord (j + 1)) st)) = _
    rw [htable, predecessorWord_eval j (j + 1) w hneq _ hcontrol]
    change run e.reverse (Function.update (Function.update st c first) c _) = _
    rw [Function.update_idem]
    rw [run_update e.reverse c havoid, show run e.reverse st = s from run_reverse _ _]
    have heval (q : Wire) :
        st q = match q with
        | .equal i => if i ≤ w then keysEqual s j (j + 1) i else false
        | _ => s q := equalityWord_eval j (j + 1) w s hs.1 hs.2.1 q
    congr 1
    simp only [first, c, Function.update_self, Function.update_of_ne (by simp :
      Wire.table (j + 1) ≠ Wire.carry (j + 1)), Function.update_of_ne (by simp :
      Wire.equal w ≠ Wire.carry (j + 1)), Function.update_of_ne (fun h => hneq (Wire.carry.inj h)),
      heval, le_refl, ite_true]
    cases s (.table (j + 1)) <;> simp

/-- The equality bit compares the natural addresses represented by the
two little-endian packet keys. -/
theorem keysEqual_eq_address (s : Wire → Bool) (a b w : ℕ) :
    keysEqual s a b w = true ↔
      natPrefix (fun i => s (.key a i)) w = natPrefix (fun i => s (.key b i)) w := by
  induction w with
  | zero => simp [keysEqual, natPrefix]
  | succ w ih =>
    have ha := natPrefix_lt (fun i => s (.key a i)) w
    have hb := natPrefix_lt (fun i => s (.key b i)) w
    cases h₁ : s (.key a w) <;> cases h₂ : s (.key b w) <;>
      simp [keysEqual, natPrefix, h₁, h₂, ih] <;> omega

/-- Decode the immutable sorted packets directly from their wires. -/
def records (w : ℕ) (s : Wire → Bool) (i : ℕ) : PaidScan.Record :=
  ⟨natPrefix (fun j => s (.key i j)) w, s (.table i), s (.value i)⟩

/-- Project the carry and user target registers. -/
def readIO (s : Wire → Bool) : PaidScan.State :=
  (fun i => s (.carry i), fun i => s (.target i))

/-- Install the new carry and user target state while leaving all other
wires at their old values. -/
def writeIO (s : Wire → Bool) (result : PaidScan.State) : Wire → Bool
  | .carry i => result.1 i
  | .target i => result.2 i
  | q => s q

/-- Lower each paid instruction to its fixed primitive gate sequence. -/
def lowerOp (w : ℕ) : PaidScan.Op → List (Gate Wire)
  | .carry i => carryWord w i
  | .read i => readWord i

/-- Each primitive word simulates its paid instruction from the same
packet and target wires and returns the reusable workspace clean. -/
theorem lowerOp_eval (w : ℕ) (op : PaidScan.Op) (s : Wire → Bool) (h : Clean s) :
    run (lowerOp w op) s = writeIO s (PaidScan.step (records w s) op (readIO s)) := by
  cases op with
  | carry i =>
    have hp : PaidScan.carryValue (records w s) (readIO s).1 i = (if s (.table i) then s (.value i)
        else match i with
          | 0 => false
          | j + 1 => keysEqual s j (j + 1) w && s (.carry j)) := by
      cases i with
      | zero => rfl
      | succ j =>
        have he := keysEqual_eq_address s j (j + 1) w
        by_cases hk : natPrefix (fun i => s (.key j i)) w =
            natPrefix (fun i => s (.key (j + 1) i)) w
        · simp [PaidScan.carryValue, records, readIO, he.mpr hk, hk.symm]
        · have he' : keysEqual s j (j + 1) w = false := Bool.eq_false_iff.mpr fun h' => hk (he.mp h')
          simp [PaidScan.carryValue, records, he', Ne.symm hk]
    rw [lowerOp, carryWord_eval w i s h, ← hp]
    funext q
    cases q with
    | carry j => by_cases hj : j = i <;> simp [writeIO, readIO, PaidScan.step, hj]
    | _ => simp [writeIO, readIO, PaidScan.step]
  | read i =>
    rw [lowerOp, readWord_eval]
    funext q
    cases q with
    | target j =>
      by_cases hj : j = i
      · subst j
        cases ht : s (.table i) <;> simp [writeIO, records, readIO, PaidScan.step, ht]
      · simp [writeIO, records, readIO, PaidScan.step, hj]
    | _ => simp [writeIO, records, readIO, PaidScan.step]

/-- A sequence of lowered instructions simulates the corresponding paid
scan exactly, on the same initial Boolean state. -/
theorem lowerWord_eval (w : ℕ) (word : List PaidScan.Op) (s : Wire → Bool) (h : Clean s) :
    run (word.flatMap (lowerOp w)) s = writeIO s (PaidScan.run (records w s) word (readIO s)) := by
  induction word generalizing s with
  | nil =>
    funext q
    cases q <;> rfl
  | cons op word ih =>
    let next := PaidScan.step (records w s) op (readIO s)
    let st := writeIO s next
    have hst : Clean st := h
    rw [List.flatMap_cons, run_append, lowerOp_eval w op s h]
    change run (word.flatMap (lowerOp w)) st = writeIO s (PaidScan.run (records w s) word next)
    rw [ih st hst]
    have hrec : records w st = records w s := rfl
    have hio : readIO st = next := rfl
    rw [hrec, hio]
    funext q
    cases q <;> rfl

/-- The full scan word uses fixed gates for the carries, request readout,
and the reversed carry schedule. -/
def compileScan (w n : ℕ) : List (Gate Wire) :=
  (PaidScan.word n).flatMap (lowerOp w)

/-- Clean scan execution reads the prefix table value into every request
and returns comparator workspace and transported carry bits to zero. -/
theorem compileScan_eval (w n : ℕ) (s : Wire → Bool) (hclean : Clean s)
    (hcarry : ∀ i, s (.carry i) = false) :
    run (compileScan w n) s = writeIO s
      (fun _ => false, fun i => Bool.xor (s (.target i))
        (if i < n ∧ s (.table i) = false then PaidScan.prefixBit (records w s) i else false)) := by
  rw [compileScan, lowerWord_eval w _ s hclean]
  have hio : readIO s = (fun _ => false, fun i => s (.target i)) :=
    Prod.ext (funext hcarry) rfl
  rw [hio, PaidScan.word_reads_and_cleans]
  rfl

/-- All per-instruction charges are obtained by counting emitted gates. -/
theorem lowerOp_count (w : ℕ) (op : PaidScan.Op) : (lowerOp w op).length ≤ 14 * w + 8 := by
  cases op with
  | read i => simp [lowerOp, readWord]
  | carry i =>
    cases i with
    | zero => simp [lowerOp, carryWord, tableWord]
    | succ j =>
      simp [lowerOp, carryWord, equalityWord_count, tableWord, predecessorWord]
      omega

/-- The serial schedule generated by this compiler pays at most this
number of fixed gates, including each inverse carry. -/
theorem compileScan_count (w n : ℕ) : (compileScan w n).length ≤ 3 * n * (14 * w + 8) := by
  have h (word : List PaidScan.Op) : (word.flatMap (lowerOp w)).length ≤ word.length * (14 * w + 8) := by
    induction word with
    | nil => simp
    | cons op word ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hop := lowerOp_count w op
      omega
  simpa only [compileScan, PaidScan.word_length] using h (PaidScan.word n)

/-- Exactly the packet and reusable work wires available to the finite scan. -/
def InRegister (w n : ℕ) : Wire → Prop
  | .key i j => i < n ∧ j < w
  | .table i | .value i | .carry i | .target i => i < n
  | .equal j => j ≤ w
  | .difference | .control => True

/-- Reusable scratch requires only one equality prefix and two further bits.
The first summand holds the packet and payload registers. -/
abbrev Register (w n : ℕ) := (Fin n × (Fin w ⊕ Fin 4)) ⊕ (Fin (w + 1) ⊕ Bool)

/-- Assign the symbolic gate wires to a layout with the stated width. -/
def address {w n : ℕ} (q : Wire) (h : InRegister w n q) : Register w n :=
  match q with
  | .key i j => .inl (⟨i, h.1⟩, .inl ⟨j, h.2⟩)
  | .table i => .inl (⟨i, h⟩, .inr 0)
  | .value i => .inl (⟨i, h⟩, .inr 1)
  | .carry i => .inl (⟨i, h⟩, .inr 2)
  | .target i => .inl (⟨i, h⟩, .inr 3)
  | .equal j => .inr (.inl ⟨j, Nat.lt_succ_of_le h⟩)
  | .difference => .inr (.inr false)
  | .control => .inr (.inr true)

/-- The inverse name map for the physical scan layout. -/
def wireName {w n : ℕ} : Register w n → Wire
  | .inl (i, .inl j) => .key i j
  | .inl (i, .inr tag) =>
    match tag.val with
    | 0 => .table i
    | 1 => .value i
    | 2 => .carry i
    | _ => .target i
  | .inr (.inl j) => .equal j
  | .inr (.inr false) => .difference
  | .inr (.inr true) => .control

/-- Address allocation never identifies two active symbolic wires. -/
theorem wireName_address {w n : ℕ} (q : Wire) (h : InRegister w n q) :
    wireName (address q h) = q := by cases q <;> rfl

/-- The designated layout counts all packet, carry, target and scratch bits. -/
theorem register_count (w n : ℕ) :
    Fintype.card (Register w n) = n * (w + 4) + (w + 3) := by
  simp [Register]

/-- The full scan's compute-uncompute sequence has no wire outside the
allocated register, even in the inverse carry pass. -/
theorem compileScan_inRegister (w n : ℕ) (g : Gate Wire) (hg : g ∈ compileScan w n)
    (q : Wire) (hq : uses g q) : InRegister w n q := by
  have he (a b : ℕ) (ha : a < n) (hb : b < n) (g : Gate Wire) (h : g ∈ equalityWord a b w)
      (hq : uses g q) : InRegister w n q := by
    rcases List.mem_cons.mp h with h | h
    · subst g
      simp only [uses] at hq
      subst q
      simp [InRegister]
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp h
      have hi' := List.mem_range.mp hi
      simp only [equalityCell, List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [uses] at hq <;>
        rcases hq with rfl | rfl | rfl <;> simp [InRegister, ha, hb, hi', hi'.le, Nat.succ_le_of_lt hi']
  obtain ⟨op, hop, hg⟩ := List.mem_flatMap.mp hg
  have hop' : ∃ i < n, op = .carry i ∨ op = .read i := by
    simp only [PaidScan.word, List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hop
    rcases hop with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
    · exact ⟨i, hi, Or.inl rfl⟩
  obtain ⟨i, hi, hopen | hopen⟩ := hop'
  · subst op
    cases i with
    | zero =>
      simp only [lowerOp, carryWord, tableWord, List.mem_singleton] at hg
      subst g
      rcases hq with rfl | rfl | rfl <;> exact hi
    | succ j =>
      have hj : j < n := by omega
      simp only [lowerOp, carryWord, List.mem_append, List.mem_reverse] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exact he j (j + 1) hj hi g hg hq
      · simp only [tableWord, List.mem_singleton] at hg
        subst g
        rcases hq with rfl | rfl | rfl <;> exact hi
      · simp only [predecessorWord, List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;>
          simp only [uses] at hq <;> rcases hq with rfl | rfl | rfl <;> simp [InRegister, hi, hj]
      · exact he j (j + 1) hj hi g hg hq
  · subst op
    simp only [lowerOp, readWord, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [uses] at hq <;>
      rcases hq with rfl | rfl | rfl <;> exact hi

/-- The names of physical registers lie within the advertised symbolic bounds. -/
private theorem wireName_inRegister {w n : ℕ} (p : Register w n) : InRegister w n (wireName p) := by
  rcases p with ⟨i, j | k⟩ | (j | b)
  · exact ⟨i.isLt, j.isLt⟩
  · fin_cases k <;> exact i.isLt
  · exact Nat.le_of_lt_succ j.isLt
  · cases b <;> trivial

/-- Allocating the name of a register recovers the same physical bit. -/
private theorem address_wireName {w n : ℕ} (p : Register w n) :
    address (wireName p) (wireName_inRegister p) = p := by
  rcases p with ⟨i, j | k⟩ | (j | b)
  · rfl
  · fin_cases k <;> rfl
  · rfl
  · cases b <;> rfl

/-- Different physical register bits have different symbolic names. -/
private theorem wireName_injective {w n : ℕ} : Function.Injective (@wireName w n) := by
  intro p q h
  have he : (⟨wireName p, wireName_inRegister p⟩ : {x // InRegister w n x}) =
      ⟨wireName q, wireName_inRegister q⟩ := Subtype.ext h
  simpa only [address_wireName] using
    congrArg (fun z : {x // InRegister w n x} => address z.val z.property) he

/-- Replace the name of each control and target by its physical address. -/
def allocateGate {w n : ℕ} (g : Gate Wire)
    (h : ∀ q, uses g q → InRegister w n q) : Gate (Register w n) :=
  match g with
  | .x t => .x (address t (h t rfl))
  | .cnot c t => .cnot (address c (h c (Or.inl rfl))) (address t (h t (Or.inr rfl)))
  | .toffoli c d t => .toffoli (address c (h c (Or.inl rfl))) (address d (h d (Or.inr (Or.inl rfl))))
      (address t (h t (Or.inr (Or.inr rfl))))

/-- Physical-address allocation commutes with a single register update. -/
private theorem update_allocated {w n : ℕ} (s : Wire → Bool) (q : Wire)
    (hq : InRegister w n q) (v : Bool) :
    Function.update (s ∘ wireName) (address q hq) v = Function.update s q v ∘ wireName := by
  funext p
  by_cases hp : p = address q hq
  · subst p
    simp [wireName_address]
  · have h' : wireName p ≠ q := by
      intro he
      exact hp (wireName_injective (he.trans (wireName_address q hq).symm))
    simp [Function.update_of_ne, hp, h']

/-- Executing an allocated gate reads and updates exactly its named wires. -/
theorem allocateGate_eval {w n : ℕ} (g : Gate Wire)
    (h : ∀ q, uses g q → InRegister w n q) (s : Wire → Bool) :
    step (allocateGate g h) (s ∘ wireName) = step g s ∘ wireName := by
  have he (a b : Wire) (ha : InRegister w n a) (hb : InRegister w n b) :
      address a ha = address b hb ↔ a = b := by
    constructor
    · intro hx
      simpa only [wireName_address] using congrArg wireName hx
    · rintro rfl
      rfl
  cases g with
  | x t => simp only [allocateGate, step, Function.comp_apply, wireName_address, update_allocated]
  | cnot c t =>
    by_cases hc : c = t <;>
      simp [allocateGate, step, he, hc, Function.comp_apply, wireName_address, update_allocated]
  | toffoli c d t =>
    by_cases hc : c = t <;> by_cases hd : d = t <;>
      simp [allocateGate, step, he, hc, hd, Function.comp_apply, wireName_address, update_allocated]

/-- Allocate an entire word without charging a comparison or rewriting the
gate semantics. The bounds are erased proof arguments. -/
def allocateWord (w n : ℕ) :
    (word : List (Gate Wire)) → (∀ g ∈ word, ∀ q, uses g q → InRegister w n q) →
      List (Gate (Register w n))
  | [], _ => []
  | g :: word, h => allocateGate g (h g List.mem_cons_self) ::
      allocateWord w n word (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- Allocation preserves execution and the exact number of gates. -/
theorem allocateWord_eval_count (w n : ℕ) (word : List (Gate Wire))
    (h : ∀ g ∈ word, ∀ q, uses g q → InRegister w n q) (s : Wire → Bool) :
    run (allocateWord w n word h) (s ∘ wireName) = run word s ∘ wireName ∧
      (allocateWord w n word h).length = word.length := by
  induction word generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons g word ih =>
    let hw := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    constructor
    · change run (allocateWord w n word hw) (step (allocateGate g (h g List.mem_cons_self)) (s ∘ wireName)) =
        run word (step g s) ∘ wireName
      rw [allocateGate_eval]
      exact (ih hw (step g s)).1
    · exact congrArg Nat.succ (ih hw s).2

/-- The emitted reversible scan on its finite register. -/
def finiteScan (w n : ℕ) : List (Gate (Register w n)) :=
  allocateWord w n (compileScan w n) (compileScan_inRegister w n)

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- A fixed primitive acts on a quantum register by the linear extension
of its reversible classical action. -/
noncomputable def permGate {R : Type} [Fintype R] [DecidableEq R] (g : Gate R) :
    Matrix (R → Bool) (R → Bool) ℂ := permMatrix (step g)

/-- On any computational basis state the linear extension of the word
produces precisely the state computed by its Booleans. -/
theorem permWord_basis {R : Type} [Fintype R] [DecidableEq R] (word : List (Gate R)) (s : R → Bool) :
    Run (1 : Matrix (R → Bool) (R → Bool) ℂ) (word.map fun g => Step.gate (permGate g))
        (Ket s) = Ket (run word s) := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    simp only [List.map_cons, run_gate, permGate, applyGate_permMatrix_ket (step_involutive g)]
    exact ih _

/-- The scan is a finite fixed-gate quantum circuit, with no oracle calls. -/
noncomputable def quantumScan (w n : ℕ) : Circuit (Register w n → Bool) :=
  (finiteScan w n).map fun g => .gate (permGate g)

/-- Every emitted scan gate is an actual unitary on the allocated register. -/
theorem quantumScan_unitary (w n : ℕ) : IsUnitaryCircuit (quantumScan w n) := by
  intro U hU
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hU
  rw [← Step.gate.inj hg]
  exact permMatrix_unitary (step_involutive g)

/-- The scan on the finite quantum register performs the intended target
XOR on each computational basis input, with scratch restored. -/
theorem quantumScan_basis (w n : ℕ) (s : Wire → Bool) (hclean : Clean s)
    (hcarry : ∀ i, s (.carry i) = false) :
    Run (1 : Matrix (Register w n → Bool) (Register w n → Bool) ℂ)
        (quantumScan w n) (Ket (s ∘ wireName)) =
      Ket (writeIO s (fun _ => false, fun i => Bool.xor (s (.target i))
        (if i < n ∧ s (.table i) = false then PaidScan.prefixBit (records w s) i else false)) ∘ wireName) := by
  rw [quantumScan, permWord_basis, finiteScan,
    (allocateWord_eval_count w n _ _ _).1, compileScan_eval w n s hclean hcarry]

/-- The executed scan has the stated serial gate-depth bound, zero oracle
calls, and a finite register of the stated width. -/
theorem quantumScan_resources (w n : ℕ) :
    Size (quantumScan w n) ≤ 3 * n * (14 * w + 8) ∧
      QueryCount (quantumScan w n) = 0 ∧ Fintype.card (Register w n) = n * (w + 4) + (w + 3) := by
  refine ⟨?_, ?_, register_count w n⟩
  · simp only [Size, quantumScan, List.length_map, finiteScan,
      (allocateWord_eval_count w n _ _ (fun _ => false)).2]
    exact compileScan_count w n
  · unfold quantumScan
    generalize finiteScan w n = word
    induction word with
    | nil => rfl
    | cons g word ih => simpa only [List.map_cons, queryCount_gate] using ih

end ExplicitQLS.ScanWords

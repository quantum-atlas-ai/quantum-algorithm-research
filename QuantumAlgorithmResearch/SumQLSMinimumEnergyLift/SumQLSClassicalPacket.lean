module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSClassicalVerify
public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSLiftPacket
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!

# Metered lift packet generation

The packet program operates on the parser's triples, sorts at most three
literals per row, and writes the fixed 64-entry local table by taking the
parity of its rank-one sign. The dimension loop doubles a unary counter,
and a single cursor walks the original clauses before using the first
clause for padding. No matrix or function-valued clause is evaluated.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators

namespace SumQLSSat.Classical

/-- Serialize a list of records by executing a writer per record and copying its spine. -/
def concatMap {α β : Type} (f : α → Eval (List β)) : List α → Eval (List β)
  | [] => op []
  | x :: xs => do
    let _ ← op ()
    let head ← f x
    let tail ← concatMap f xs
    append tail head

/-- Record order agrees with flat mapping the individual writers. -/
@[simp] theorem concatMap_value {α β : Type} (f : α → Eval (List β)) (xs : List α) :
    (concatMap f xs).value = xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [concatMap, ih]

/-- Each record writer and its output copy contribute to the total. -/
theorem concatMap_steps {α β : Type} (f : α → Eval (List β)) (xs : List α) (b len : Nat)
    (h : ∀ x ∈ xs, (f x).steps ≤ b ∧ (f x).value.length ≤ len) :
    (concatMap f xs).steps ≤ xs.length * (b + 2 * len + 2) + 1 := by
  induction xs with
  | nil => simp [concatMap]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih fun y hy => h y (by simp [hy])
    simp only [concatMap, steps_bind, steps_op, append_steps, List.length_cons, Nat.succ_mul]
    nlinarith

/-- Insert an addressed literal, paying for each comparison and visited cell. -/
def insertLit {n : Nat} (lit : Fin n × Bool) : List (Fin n × Bool) → Eval (List (Fin n × Bool))
  | [] => op [lit]
  | x :: xs => do
    let _ ← op ()
    let first ← le lit.1.val x.1.val
    if first then op (lit :: x :: xs)
    else
      let rest ← insertLit lit xs
      op (x :: rest)

/-- The insertion uses wire order. -/
@[simp] theorem insertLit_value {n : Nat} (x : Fin n × Bool) (xs : List (Fin n × Bool)) :
    (insertLit x xs).value = xs.orderedInsert (fun a b => a.1 ≤ b.1) x := by
  induction xs with
  | nil => simp [insertLit]
  | cons y ys ih =>
    have hh : x.1 ≤ y.1 ↔ x.1.val ≤ y.1.val := Iff.rfl
    by_cases h : x.1.val ≤ y.1.val <;> simp [insertLit, ih, hh, h]

/-- An insertion has at most one comparison per visited list cell. -/
theorem insertLit_steps {n : Nat} (x : Fin n × Bool) (xs : List (Fin n × Bool)) :
    (insertLit x xs).steps ≤ xs.length * (n + 2) + 1 := by
  induction xs with
  | nil => simp [insertLit]
  | cons y ys ih =>
    have hc := le_steps x.1.val y.1.val
    have hi := x.1.isLt
    simp only [insertLit, steps_bind, steps_op, List.length_cons, Nat.succ_mul]
    split <;> (try simp only [steps_bind, steps_op]) <;> omega

/-- Sort literals by address via the metered insertion operation. -/
def sortLits {n : Nat} : List (Fin n × Bool) → Eval (List (Fin n × Bool))
  | [] => op []
  | x :: xs => do
    let _ ← op ()
    let tail ← sortLits xs
    insertLit x tail

/-- Erasing the meter gives insertion sort on addresses. -/
@[simp] theorem sortLits_value {n : Nat} (xs : List (Fin n × Bool)) :
    (sortLits xs).value = xs.insertionSort (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [sortLits]
  | cons x xs ih => simp [sortLits, ih]

/-- Sorting keeps all literal records, including their bits. -/
theorem sortLits_perm {n : Nat} (xs : List (Fin n × Bool)) :
    (sortLits xs).value.Perm xs := by
  rw [sortLits_value]
  exact List.perm_insertionSort _ _

/-- Sorting a three-literal row requires boundedly many unary comparisons. -/
theorem sortLits_steps {n : Nat} (xs : List (Fin n × Bool)) (hs : xs.length ≤ 3) :
    (sortLits xs).steps ≤ 32 * (n + 1) := by
  have hb (ys : List (Fin n × Bool)) : (sortLits ys).steps ≤
      (ys.length + 1) ^ 2 * (n + 2) := by
    induction ys with
    | nil => simp [sortLits]
    | cons y ys ih =>
      have hi := insertLit_steps y (sortLits ys).value
      rw [(sortLits_perm ys).length_eq] at hi
      simp only [sortLits, steps_bind, steps_op, List.length_cons]
      nlinarith
  exact (hb xs).trans (by
    have h := Nat.mul_le_mul_right (n + 2)
      (Nat.pow_le_pow_left (show xs.length + 1 ≤ 4 by omega) 2)
    omega)

/-- The sorted addresses are the canonical support order of the clause packet. -/
theorem sorted_support {n : Nat} (us : List Nat) (hu : us.length ≤ 3)
    (nd : ((us.filterMap (slot n)).map Prod.fst).Nodup) :
    ((sortLits (literals n us).value).value.map Prod.fst) = (clauseOf n us hu).support.sort := by
  let ps := (sortLits (literals n us).value).value
  have hp : ps.Perm (us.filterMap (slot n)) := by simpa only [ps, literals_value] using
    (sortLits_perm (literals n us).value)
  have hd := (hp.map Prod.fst).nodup_iff.mpr nd
  have ho : ps.Pairwise (fun a b => a.1 ≤ b.1) := by
    dsimp only [ps]
    rw [sortLits_value]
    exact List.pairwise_insertionSort _ _
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · simpa only [List.pairwise_map] using ho
  · exact Finset.pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup hd (Finset.sort_nodup _ _)).2
    intro i
    rw [(hp.map Prod.fst).mem_iff, Finset.mem_sort, clauseOf_mem]
    simp [List.mem_map]

/-- The sign represented by one table bit. -/
def signed (b : Bool) : Int := if b then -1 else 1

/-- Exclusive-or composes the signs of two factors. -/
theorem signed_xor (a b : Bool) : signed (a ^^ b) = signed a * signed b := by
  cases a <;> cases b <;> decide

/-- Compute one local entry by consuming one bit from both pattern addresses per literal. -/
def rankEntry {n : Nat} (a b : Nat) : List (Fin n × Bool) → Eval (Bool × Bool)
  | [] => op (true, false)
  | x :: xs => do
    let _ ← op ()
    let (q, u) ← half a
    let (r, v) ← half b
    let (diag, negative) ← rankEntry q r xs
    op (diag && (u == v), negative ^^ ((u ^^ v) && x.2))

/-- The entry's diagonal bit tests equality and its sign multiplies every local factor. -/
theorem rankEntry_spec {n : Nat} (ps : List (Fin n × Bool)) (a b : Nat) :
    ((rankEntry a b ps).value.1 = true ↔
      ∀ i : Fin ps.length, a.testBit i.val = b.testBit i.val) ∧
    signed (rankEntry a b ps).value.2 = ∏ i : Fin ps.length,
      signed ((a.testBit i.val ^^ b.testBit i.val) && ps[i].2) := by
  induction ps generalizing a b with
  | nil => simp [rankEntry, signed]
  | cons x xs ih =>
    have hd (c : Nat) : (c % 2 == 1) = c.testBit 0 := by
      apply Bool.eq_iff_iff.mpr
      simp
    obtain ⟨hdiag, hsign⟩ := ih (a / 2) (b / 2)
    simp only [rankEntry, value_bind, value_op, half_value, hd, Bool.and_eq_true, beq_iff_eq,
      List.length_cons]
    constructor
    · simpa [Fin.forall_fin_succ, Nat.testBit_succ, and_comm] using
        (and_congr hdiag (Iff.rfl : (a.testBit 0 = b.testBit 0) ↔ _))
    · rw [signed_xor, hsign, Fin.prod_univ_succ]
      simp [Nat.testBit_succ, mul_comm]

/-- A local entry uses bounded-length addresses and reads each literal once. -/
theorem rankEntry_steps {n : Nat} (ps : List (Fin n × Bool)) (a b : Nat)
    (ha : a < 8) (hb : b < 8) : (rankEntry a b ps).steps ≤ 18 * ps.length + 1 := by
  induction ps generalizing a b with
  | nil => simp [rankEntry]
  | cons x xs ih =>
    have h₁ := half_steps a
    have h₂ := half_steps b
    have h₃ := ih (a / 2) (b / 2) (by omega) (by omega)
    simp only [rankEntry, steps_bind, steps_op, half_value, List.length_cons]
    omega

/-- Bit pair stored in the compiler protocol for one fixed table index. -/
def tableBits {n : Nat} (ps : List (Fin n × Bool)) (idx : Fin 64) : Eval (List Bool) := do
  let (a, b) ← op (idx.val / 8, idx.val % 8)
  let (diag, sign) ← rankEntry a b ps
  op [diag, sign]

/-- Two bits are written for each local entry. -/
@[simp] theorem tableBits_length {n : Nat} (ps : List (Fin n × Bool)) (idx : Fin 64) :
    (tableBits ps idx).value.length = 2 := by
  simp only [tableBits, value_bind, value_op]
  rfl

/-- The fixed table-index dispatch and entry scan have bounded cost. -/
theorem tableBits_steps {n : Nat} (ps : List (Fin n × Bool)) (idx : Fin 64)
    (h : ps.length ≤ 3) : (tableBits ps idx).steps ≤ 57 := by
  have hi := idx.isLt
  have ht := rankEntry_steps ps (idx.val / 8) (idx.val % 8) (by omega) (by omega)
  simp only [tableBits, steps_bind, value_op, steps_op]
  omega

/-- Emit one local row with a sorted support and its 64 two-bit entries. -/
def writeRow (n : Nat) (us : List Nat) : Eval (List Bool) := do
  let ps ← literals n us
  let ps ← sortLits ps
  let k ← length ps
  let arity ← field k
  let support ← concatMap (fun x => field x.1.val) ps
  let table ← concatMap (tableBits ps) (List.finRange 64)
  let tail ← append table support
  append tail arity

/-- Relate a physical table address to its supported variable in the mathematical packet. -/
noncomputable def supportIndex {n : Nat} (c : Clause n) (ps : List (Fin n × Bool))
    (hs : ps.map Prod.fst = c.support.sort) : Fin ps.length ≃ c.support :=
  Equiv.ofBijective (fun i => ⟨ps[i].1, by
    apply (Finset.mem_sort (s := c.support) (· ≤ ·)).mp
    rw [← hs]
    exact List.mem_map.mpr ⟨ps[i], List.getElem_mem i.isLt, rfl⟩⟩) (by
    have hn := Finset.sort_nodup c.support (· ≤ ·)
    rw [← hs] at hn
    constructor
    · intro i j h
      have hget := hn.injective_get
      let fi : Fin (ps.map Prod.fst).length := ⟨i.val, by simp⟩
      let fj : Fin (ps.map Prod.fst).length := ⟨j.val, by simp⟩
      have hh : (ps.map Prod.fst).get fi = (ps.map Prod.fst).get fj := by
        simpa [fi, fj, List.get_eq_getElem] using congrArg Subtype.val h
      exact Fin.ext (congrArg (fun k : Fin (ps.map Prod.fst).length => k.val) (hget hh))
    · intro i
      have hm : i.val ∈ ps.map Prod.fst := by rw [hs]; exact (Finset.mem_sort _).mpr i.property
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨j, hj⟩, Subtype.ext he⟩)

/-- The support index uses the same bit position as the public packet convention. -/
theorem supportIndex_bit {n : Nat} (c : Clause n) (ps : List (Fin n × Bool))
    (hs : ps.map Prod.fst = c.support.sort) (a : Nat) (i : Fin ps.length) :
    tablePattern c a (supportIndex c ps hs i) = a.testBit i.val := by
  have hi : i.val < c.support.sort.length := by rw [← hs, List.length_map]; exact i.isLt
  have he : c.support.sort[i.val] = (ps[i]).1 := by
    have hh := List.getElem_map (f := Prod.fst) (l := ps)
      (i := i.val) (h := by simp)
    simp only [hs] at hh
    exact hh
  simp only [tablePattern, supportIndex, Equiv.ofBijective_apply]
  rw [← he]
  congr 1
  exact List.get_idxOf (Finset.sort_nodup _ _) ⟨i.val, hi⟩

/-- Each concrete emitted pair agrees with the original table entry. -/
theorem tableBits_spec {n : Nat} (c : Clause n) (ps : List (Fin n × Bool))
    (hs : ps.map Prod.fst = c.support.sort)
    (hb : ∀ i : Fin ps.length, c.badBit (supportIndex c ps hs i) = ps[i].2)
    (k : Fin 64) :
    (tableBits ps k).value =
      tableEntry c (tablePattern c (k.val / 8)) (tablePattern c (k.val % 8)) := by
  let a := k.val / 8
  let b := k.val % 8
  let e := supportIndex c ps hs
  obtain ⟨hd, hsign⟩ := rankEntry_spec ps a b
  have hdiag : (rankEntry a b ps).value.1 =
      decide (∀ i : c.support, tablePattern c a i = tablePattern c b i) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hd]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa [e, supportIndex_bit] using h j
    · intro h i
      simpa [e, supportIndex_bit] using h (e i)
  have hp : signed (rankEntry a b ps).value.2 =
      tableSign c (tablePattern c a) (tablePattern c b) := by
    rw [hsign]
    apply Fintype.prod_equiv e
    intro i
    simp only [e, supportIndex_bit, hb, signed]
  have hneg : (rankEntry a b ps).value.2 =
      decide (tableSign c (tablePattern c a) (tablePattern c b) = -1) := by
    rw [← hp]
    cases (rankEntry a b ps).value.2 <;> decide
  simp only [tableBits, value_bind, value_op, tableEntry]
  change [(rankEntry a b ps).value.1, (rankEntry a b ps).value.2] = _
  rw [hdiag, hneg]

/-- The metered writer serializes the exact unrounded local packet. -/
theorem writeRow_spec {n : Nat} (us : List Nat) (hu : us.length ≤ 3)
    (nd : ((us.filterMap (slot n)).map Prod.fst).Nodup) :
    (writeRow n us).value = localPacket (clauseOf n us hu) := by
  let ps := (sortLits (literals n us).value).value
  let c := clauseOf n us hu
  have hs : ps.map Prod.fst = c.support.sort := sorted_support us hu nd
  have hl := congrArg List.length hs
  simp only [List.length_map, Finset.length_sort] at hl
  have hb (i : Fin ps.length) : c.badBit (supportIndex c ps hs i) = ps[i].2 := by
    have hp : ps.Perm (us.filterMap (slot n)) := by
      simpa only [ps, literals_value] using (sortLits_perm (literals n us).value)
    simpa only [supportIndex, Equiv.ofBijective_apply] using
      clauseOf_badBit us hu nd ps[i] (hp.mem_iff.mp (List.getElem_mem i.isLt))
  simp only [writeRow, value_bind, length_value, field_value, concatMap_value, append_value]
  change bitField ps.length ++ ((ps.flatMap fun x => bitField x.1.val) ++
    ((List.finRange 64).flatMap (fun k => (tableBits ps k).value))) = _
  rw [hl]
  simp only [localPacket, localTable, List.ofFn_eq_map, List.flatten_eq_flatMap,
    List.flatMap_map, List.append_assoc]
  rw [← hs, List.flatMap_map]
  congr 3
  funext k
  exact tableBits_spec c ps hs hb k

/-- Row construction pays for slot decoding, sorting, the address fields and all table cells. -/
theorem writeRow_steps (n : Nat) (us : List Nat) (hu : us.length ≤ 3)
    (hb : ∀ u ∈ us, u ≤ 2 * n) : (writeRow n us).steps ≤ 8192 * (n + 1) := by
  let ls := (literals n us).value
  let ps := (sortLits ls).value
  have hls : ls.length ≤ 3 := by
    dsimp [ls]
    rw [literals_value]
    exact (List.length_filterMap_le _ _).trans hu
  have hps : ps.length ≤ 3 := (sortLits_perm ls).length_eq.le.trans hls
  let writeAddr := fun x : Fin n × Bool => field x.1.val
  have haddr : ∀ x ∈ ps, (writeAddr x).steps ≤ 2 * n + 1 ∧
      (writeAddr x).value.length ≤ n + 1 := by
    intro x _
    have hx := x.1.isLt
    simp [writeAddr, bitField]
  have ha := concatMap_steps writeAddr ps (2 * n + 1) (n + 1) haddr
  have hat : (concatMap writeAddr ps).value.length ≤ 3 * (n + 1) := by
    have haux (ys : List (Fin n × Bool)) :
        (ys.flatMap fun x => bitField x.1.val).length ≤ ys.length * (n + 1) := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        have hy := y.1.isLt
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
          bitField, List.length_replicate, List.length_nil] at *
        omega
    rw [concatMap_value]
    have h := Nat.mul_le_mul_right (n + 1) hps
    simpa only [writeAddr, field_value] using (haux ps).trans h
  have ht := concatMap_steps (tableBits ps) (List.finRange 64) 57 2
    (fun k _ => ⟨tableBits_steps ps k hps, (tableBits_length ps k).le⟩)
  simp only [List.length_finRange] at ht
  have hl := literals_steps n (2 * n) us hb
  have ho := sortLits_steps ls hls
  simp only [writeRow, steps_bind, length_value, length_steps, field_steps, append_steps,
    field_value, bitField, List.length_append, List.length_replicate, List.length_singleton]
  change (literals n us).steps + ((sortLits ls).steps + (2 * ps.length + 1 +
    (2 * ps.length + 1 + ((concatMap writeAddr ps).steps +
      ((concatMap (tableBits ps) (List.finRange 64)).steps +
        (2 * (concatMap writeAddr ps).value.length + 1 + (2 * (ps.length + 1) + 1))))))) ≤ _
  nlinarith


/-- Find the first power of two covering the original row count. The countdown is
a unary counter with enough cells to reach that power. -/
def grow (m k q : Nat) : Nat → Eval (Nat × Nat)
  | 0 => op (k, q)
  | fuel + 1 => do
    let fit ← le m q
    if fit then op (k, q)
    else
      let twice ← add q q
      let next ← op (k + 1)
      grow m next twice fuel

/-- The counted doubling loop returns the same width and power as binary padding. -/
theorem grow_value (m k fuel : Nat) (hk : k ≤ Nat.clog 2 m)
    (hf : Nat.clog 2 m ≤ k + fuel) :
    (grow m k (2 ^ k) fuel).value = (Nat.clog 2 m, 2 ^ Nat.clog 2 m) := by
  induction fuel generalizing k with
  | zero =>
    have h : k = Nat.clog 2 m := by omega
    simp [grow, h]
  | succ fuel ih =>
    have hp : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) _
    simp only [grow, value_bind, le_value, decide_eq_true_eq]
    split
    · rename_i h
      have he : k = Nat.clog 2 m := Nat.le_antisymm hk (Nat.clog_le_of_le_pow h)
      simp [he]
    · rename_i h
      have hlt : k < Nat.clog 2 m := by
        by_contra! hn
        have he : k = Nat.clog 2 m := Nat.le_antisymm hk hn
        exact h (he ▸ hp)
      simpa only [value_bind, value_op, add_value, pow_succ, Nat.mul_two] using
        ih (k + 1) (by omega) (by omega)

/-- Each doubling iteration scans counters bounded by twice the row count. -/
theorem grow_steps (m k fuel : Nat) (hm : 0 < m) (hk : k ≤ Nat.clog 2 m) :
    (grow m k (2 ^ k) fuel).steps ≤ fuel * (3 * m + 4) + 1 := by
  induction fuel generalizing k with
  | zero => simp [grow]
  | succ fuel ih =>
    have hle := le_steps m (2 ^ k)
    have hq := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (binary_padding_bounds hm).2.2
    simp only [grow, steps_bind, le_value, decide_eq_true_eq, Nat.succ_mul]
    split
    · simp only [steps_op]; omega
    · rename_i h
      have hlt : k < Nat.clog 2 m := by
        by_contra! hn
        have he : k = Nat.clog 2 m := Nat.le_antisymm hk hn
        exact h (he ▸ Nat.le_pow_clog (by decide) m)
      have hi := ih (k + 1) (by omega)
      rw [pow_succ, Nat.mul_two] at hi
      simp only [steps_bind, add_steps, add_value, steps_op, value_op]
      nlinarith

/-- Allocate exactly the required row spine, copying references to original rows
and then using the first row for every remaining slot. -/
def padRows (first : List Nat) (rs : List (List Nat)) : Nat → Eval (List (List Nat))
  | 0 => op []
  | q + 1 => do
    let (row, remaining) ← op (match rs with | [] => (first, []) | x :: xs => (x, xs))
    let tail ← padRows first remaining q
    op (row :: tail)

/-- The padded row count is exactly the requested dimension. -/
@[simp] theorem padRows_length (first : List Nat) (rs : List (List Nat)) (q : Nat) :
    (padRows first rs q).value.length = q := by
  induction q generalizing rs with
  | zero => rfl
  | succ q ih => cases rs <;> simp [padRows, ih]

/-- The padded row at each index is the corresponding input row or the first row. -/
theorem padRows_get (first : List Nat) (rs : List (List Nat)) (q i : Nat) (hi : i < q) :
    (padRows first rs q).value[i]'(by simpa using hi) = rs[i]?.getD first := by
  induction q generalizing i rs with
  | zero => omega
  | succ q ih =>
    cases i with
    | zero => cases rs <;> simp [padRows]
    | succ i =>
      have hi' : i < q := by omega
      cases rs with
      | nil =>
        simpa [padRows] using ih [] i hi'
      | cons x xs =>
        simpa [padRows] using ih xs i hi'

/-- The padded spine takes one read and one construction per row. -/
@[simp] theorem padRows_steps (first : List Nat) (rs : List (List Nat)) (q : Nat) :
    (padRows first rs q).steps = 2 * q + 1 := by
  induction q generalizing rs with
  | zero => rfl
  | succ q ih => cases rs <;> simp [padRows, ih] <;> omega

/-- Assemble the five unary fields of the lift header. -/
def writeHeader (n q : Nat) : Eval (List Bool) := do
  let sum ← add n q
  let shifted ← op (sum + 8)
  let shift ← add shifted shifted
  let fields ← op [n, q, shift, sum + 14, 0]
  concatMap field fields

/-- The header contains the same width, spectrum, precision and RHS fields. -/
@[simp] theorem writeHeader_value (n q : Nat) :
    (writeHeader n q).value = bitField n ++ bitField q ++ bitField (shiftExponent n q) ++
      bitField (precisionExponent n q) ++ bitField 0 := by
  have h : n + q + 8 + (n + q + 8) = 2 * (n + q + 8) := by omega
  simp [writeHeader, shiftExponent, precisionExponent, h]

/-- Header emission pays for unary arithmetic, writing and copying each field. -/
theorem writeHeader_steps (n q : Nat) : (writeHeader n q).steps ≤ 512 * (n + q + 1) := by
  let regs := [n, q, n + q + 8 + (n + q + 8), n + q + 14, 0]
  have hreg (x : Nat) (hx : x ∈ regs) : x ≤ 2 * (n + q + 8) := by
    simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hf := concatMap_steps field regs (4 * (n + q + 8) + 1) (2 * (n + q + 8) + 1)
    (fun x hx => by
      have h := hreg x hx
      simp only [field_steps, field_value, bitField, List.length_append,
        List.length_replicate, List.length_singleton]
      omega)
  simp only [writeHeader, steps_bind, add_value, add_steps, value_op, steps_op]
  change q + 1 + (1 + (n + q + 8 + 1 + (1 + (concatMap field regs).steps))) ≤ _
  have hr : regs.length = 5 := rfl
  rw [hr] at hf
  omega

/-- The emitted packet carries its logical label width beside the bit stream. -/
structure Packet where
  labels : Nat
  bits : List Bool

/-- Construct the full padded packet from a nonempty raw clause stream. -/
def encode (n : Nat) (first : List Nat) (tail : List (List Nat)) : Eval Packet := do
  let m ← length (first :: tail)
  let (l, q) ← grow m 0 1 m
  let padded ← padRows first (first :: tail) q
  let header ← writeHeader n q
  let body ← concatMap (writeRow n) padded
  let bits ← append body header
  op ⟨l, bits⟩

/-- The computed padding and serialization agree with the compiler's mathematical input. -/
theorem encode_spec {s : Nat} (p : Input s) (first : List Nat) (tail : List (List Nat))
    (hr : p.raw = first :: tail) :
    let hm : 0 < p.parsed.clauses.length := by simp [hr]
    (encode p.n first tail).value.labels = Nat.clog 2 p.parsed.clauses.length ∧
    (encode p.n first tail).value.bits = paddedLiftBits p.parsed hm := by
  let m := (first :: tail).length
  let l := Nat.clog 2 m
  let q := 2 ^ l
  have hm : 0 < p.parsed.clauses.length := by simp [hr]
  have hlen : p.parsed.clauses.length = m := by simp [m, hr]
  have h := grow_value m 0 m (Nat.zero_le _) (by simpa using (binary_padding_bounds
    (show 0 < m by simp [m])).1)
  change (grow m 0 1 m).value = (l, q) at h
  simp only [encode, value_bind, length_value, ← show m = (first :: tail).length by rfl,
    h, value_op]
  have hwidth : Nat.clog 2 p.parsed.clauses.length = l := congrArg (Nat.clog 2) hlen
  refine ⟨hwidth.symm, ?_⟩
  simp only [append_value, concatMap_value, writeHeader_value, paddedLiftBits]
  let F : Formula p.n (2 ^ Nat.clog 2 p.parsed.clauses.length) :=
    padFormula p.parsed.formula hm _
  change _ = liftBits F
  have hrows : ((padRows first (first :: tail) q).value.map (fun us => (writeRow p.n us).value)) =
      List.ofFn (fun i => localPacket (F i)) := by
    apply List.ext_getElem
    · simp only [List.length_map, padRows_length, List.length_ofFn, q, hwidth]
    · intro i hi hj
      have hiq : i < q := by simpa using hi
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [padRows_get first (first :: tail) q i hiq]
      by_cases he : i < m
      · have hi' : i < p.parsed.clauses.length := by simpa [hlen] using he
        have hir : i < p.raw.length := by simpa using hi'
        have hu : p.raw[i] ∈ p.raw := List.getElem_mem hir
        have eqRaw : (first :: tail)[i]?.getD first = p.raw[i] := by
          rw [← hr, List.getElem?_eq_getElem hir, Option.getD_some]
        rw [eqRaw, writeRow_spec _ (p.triples _ hu).le (p.raw_nodup hu)]
        unfold F padFormula
        rw [dite_eq_left hi', Input.formula_get]
      · have hnone : (first :: tail)[i]? = none := List.getElem?_eq_none (by simpa [m] using he)
        have hfirst : p.raw[0]'(by simp [hr]) = first := by simp [hr]
        have hmem : first ∈ p.raw := by simp [hr]
        rw [hnone, Option.getD_none, writeRow_spec _ (p.triples _ hmem).le (p.raw_nodup hmem)]
        unfold F padFormula
        rw [dite_eq_right (by simpa [hlen] using he), Input.formula_get]
        simp [hfirst]
  have hb := congrArg List.flatten hrows
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] at hb
  unfold liftBits
  simp only [List.flatten_eq_flatMap, ← hb, List.append_assoc]
  have hw : 2 ^ Nat.clog 2 p.parsed.clauses.length = q := congrArg (2 ^ ·) hwidth
  rw [hw]

/-- The packet run has a quadratic bound in the original bit length. -/
theorem encode_steps {s : Nat} (p : Input s) (first : List Nat) (tail : List (List Nat))
    (hr : p.raw = first :: tail) : (encode p.n first tail).steps ≤ 40000 * (s + 1) ^ 2 := by
  let m := (first :: tail).length
  let l := Nat.clog 2 m
  let q := 2 ^ l
  have hm : 0 < m := by simp [m]
  have hms : m ≤ s := by simpa [hr, m] using p.m_le
  have hq : q ≤ 2 * m := (binary_padding_bounds hm).2.2
  have hn := p.n_le
  have h := grow_value m 0 m (Nat.zero_le _) (by simpa using (binary_padding_bounds hm).1)
  change (grow m 0 1 m).value = (l, q) at h
  have ht := grow_steps m 0 m hm (Nat.zero_le _)
  change (grow m 0 1 m).steps ≤ _ at ht
  have hk := writeHeader_steps p.n q
  let pr := (padRows first (first :: tail) q).value
  have hpr (us : List Nat) (hu : us ∈ pr) : us ∈ p.raw := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hiq : i < q := by simpa [pr] using hi
    dsimp only [pr]
    rw [padRows_get first (first :: tail) q i hiq]
    by_cases hi : i < (first :: tail).length
    · rw [hr, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · rw [hr, List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
      simp
  have hbody := concatMap_steps (writeRow p.n) pr (8192 * (p.n + 1)) (3 * p.n + 132)
    (fun us hus => by
      have hu := hpr us hus
      have h3 := (p.triples _ hu).le
      refine ⟨writeRow_steps _ _ h3 (fun _ hv => p.slot_le hu hv), ?_⟩
      rw [writeRow_spec _ h3 (p.raw_nodup hu)]
      exact localPacket_length _)
  have hh : (writeHeader p.n q).value.length ≤ 4 * (p.n + q + 8) + 5 := by
    simp [shiftExponent, precisionExponent, bitField]
    omega
  rw [show pr.length = q by simp [pr]] at hbody
  simp only [encode, steps_bind, length_value, length_steps]
  change 2 * m + 1 + ((grow m 0 1 m).steps + (let (_, w) := (grow m 0 1 m).value
    (padRows first (first :: tail) w).steps + ((writeHeader p.n w).steps +
      ((concatMap (writeRow p.n) (padRows first (first :: tail) w).value).steps +
        ((append (concatMap (writeRow p.n) (padRows first (first :: tail) w).value).value
          (writeHeader p.n w).value).steps + 1))))) ≤ _
  rw [h]
  simp only [padRows_steps, append_steps]
  change 2 * m + 1 + ((grow m 0 1 m).steps + (2 * q + 1 + ((writeHeader p.n q).steps +
      ((concatMap (writeRow p.n) pr).steps + (2 * (writeHeader p.n q).value.length + 1 + 1))))) ≤ _
  have hb := Nat.mul_le_mul (show q ≤ 2 * s by omega)
    (show 8192 * (p.n + 1) + 2 * (3 * p.n + 132) + 2 ≤ 8500 * (s + 1) by omega)
  have hg := Nat.mul_le_mul hms (show 3 * m + 4 ≤ 4 * (s + 1) by omega)
  nlinarith

end SumQLSSat.Classical

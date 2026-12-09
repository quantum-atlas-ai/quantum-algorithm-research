module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSClassicalCodec
import Mathlib.Data.List.Nodup

/-!

# Sequential measurement checks

Each original clause is visited once. Repeated padding clauses have the same
truth value as the first original clause, so the verifier can omit them.
Reading an addressed measurement bit pays for advancing its wire cursor.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace SumQLSSat.Classical

/-- The original clause array and the raw list have the same length. -/
@[simp] theorem Input.parsed_length {s : Nat} (p : Input s) :
    p.parsed.clauses.length = p.raw.length := by
  simp [Input.parsed, InputRows.clauses]

/-- The interpretation at each clause index is its raw row's interpretation. -/
theorem Input.formula_get {s : Nat} (p : Input s) (j : Fin p.parsed.clauses.length) :
    p.parsed.formula j = clauseOf p.n (p.raw[j.val]'(by simpa using j.isLt))
      (p.triples _ (List.getElem_mem _)).le := by
  unfold ParsedFormula.formula Input.parsed InputRows.clauses
  let f (u : {x // x ∈ p.raw}) := clauseOf p.n u.1 (p.triples _ u.2).le
  have hj : j.val < (p.raw.attach.map f).length := by
    simpa [Input.parsed, InputRows.clauses, f] using j.isLt
  change @Eq (Clause p.n) ((p.raw.attach.map f)[j.val]'hj) _
  rw [List.getElem_map, List.getElem_attach]

/-- Every slot of a parsed row is a bounded unary field. -/
theorem Input.slot_le {s : Nat} (p : Input s) {us : List Nat} (hm : us ∈ p.raw)
    {u : Nat} (hu : u ∈ us) : u ≤ 2 * p.n := by
  have h := List.all_eq_true.mp p.legal us hm
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 u hu)

/-- Parsed row addresses are distinct. -/
theorem Input.raw_nodup {s : Nat} (p : Input s) {us : List Nat} (hm : us ∈ p.raw) :
    ((us.filterMap (slot p.n)).map Prod.fst).Nodup := by
  rw [List.map_filterMap]
  exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp p.legal us hm)).2

/-- Membership in the interpreted support is occurrence as a literal address. -/
theorem clauseOf_mem {n : Nat} (us : List Nat) (h : us.length ≤ 3) (i : Fin n) :
    i ∈ (clauseOf n us h).support ↔ ∃ x ∈ us.filterMap (slot n), x.1 = i := by
  simp [clauseOf]

/-- A normalized clause's falsifying bit equals the one in its unique slot. -/
theorem clauseOf_badBit {n : Nat} (us : List Nat) (h : us.length ≤ 3)
    (nd : ((us.filterMap (slot n)).map Prod.fst).Nodup)
    (x : Fin n × Bool) (hx : x ∈ us.filterMap (slot n)) :
    (clauseOf n us h).badBit ⟨x.1, (clauseOf_mem us h x.1).2 ⟨x, hx, rfl⟩⟩ = x.2 := by
  let ps := us.filterMap (slot n)
  have hf : ps.find? (fun y => y.1 == x.1) = some x := by
    cases he : ps.find? (fun y => y.1 == x.1) with
    | none =>
      have hh := List.find?_eq_none.mp he x hx
      simp at hh
    | some y =>
      have hy := List.mem_of_find?_eq_some he
      have hab : y.1 = x.1 := by
        have hb : (y.1 == x.1) = true := List.find?_some (p := fun z : Fin n × Bool => z.1 == x.1) he
        exact beq_iff_eq.mp hb
      have := List.inj_on_of_nodup_map nd hy hx hab
      simp [this]
  change ((ps.find? (fun y => y.1 == x.1)).map Prod.snd).getD false = _
  simp [hf]

/-- A row is violated precisely when every occupied slot matchWire. -/
theorem clauseOf_bad {n : Nat} (us : List Nat) (h : us.length ≤ 3)
    (nd : ((us.filterMap (slot n)).map Prod.fst).Nodup) (a : Assignment n) :
    (clauseOf n us h).bad a ↔ ∀ x ∈ us.filterMap (slot n), a x.1 = x.2 := by
  constructor
  · intro hb x hx
    have hi := hb ⟨x.1, (clauseOf_mem us h x.1).2 ⟨x, hx, rfl⟩⟩
    rwa [clauseOf_badBit us h nd x hx] at hi
  · intro hb i
    obtain ⟨x, hx, he⟩ := (clauseOf_mem us h i.val).1 i.property
    have hs := hb x hx
    rw [← clauseOf_badBit us h nd x hx] at hs
    exact Eq.trans (congrArg a he.symm) (hs.trans (by congr 1; exact Subtype.ext he))

/-- Compare the indicated measured wire with the literal's falsifying bit. -/
def matchWire {n : Nat} (offset : Nat) (bits : List Bool) (x : Fin n × Bool) : Eval Bool := do
  let addr ← add offset x.1.val
  let b ← bitAt bits addr
  op (b == x.2)

/-- Check the clause by scanning its occupied slots. -/
def checkRow (n offset : Nat) (bits : List Bool) (us : List Nat) : Eval Bool := do
  let ls ← literals n us
  let violated ← all (matchWire offset bits) ls
  op (!violated)

/-- The measured comparison scans at most the addressed prefix. -/
theorem matchWire_steps {n : Nat} (offset : Nat) (bits : List Bool) (x : Fin n × Bool) :
    (matchWire offset bits x).steps ≤ offset + 2 * n + 3 := by
  have h := bitAt_steps bits (offset + x.1.val)
  have hx := x.1.isLt
  simp only [matchWire, steps_bind, add_steps, add_value, steps_op]
  omega

/-- A single verification costs linear time in the register width. -/
theorem checkRow_steps (n offset : Nat) (bits : List Bool) (us : List Nat)
    (hu : us.length ≤ 3) (hb : ∀ u ∈ us, u ≤ 2 * n) :
    (checkRow n offset bits us).steps ≤ 64 * (offset + n + 1) := by
  have hl := literals_steps n (2 * n) us hb
  have hs := all_steps (matchWire (n := n) offset bits) (literals n us).value
    (offset + 2 * n + 3) (fun x _ => matchWire_steps offset bits x)
  have hlen : (literals n us).value.length ≤ 3 := by
    rw [literals_value]
    exact (List.length_filterMap_le _ _).trans hu
  have h₁ := Nat.mul_le_mul_right (3 * (2 * n) + 7) hu
  have h₂ := Nat.mul_le_mul_right (offset + 2 * n + 3 + 1) hlen
  simp only [checkRow, steps_bind, steps_op]
  omega

/-- The scan computes the same predicate as the interpreted clause. -/
theorem checkRow_value (n offset : Nat) (bits : List Bool) (us : List Nat)
    (hu : us.length ≤ 3) (nd : ((us.filterMap (slot n)).map Prod.fst).Nodup) :
    (checkRow n offset bits us).value = true ↔
      ¬ (clauseOf n us hu).bad (fun i => bits[offset + i.val]?.getD false) := by
  simp only [checkRow, matchWire, value_bind, all_value, literals_value, add_value, bitAt_value,
    value_op, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, beq_iff_eq]
  rw [clauseOf_bad us hu nd]

/-- The register-size check and the original clause scan are both metered. -/
def verifyRows (p : InputRows) (offset : Nat) (bits : List Bool) : Eval Bool := do
  let width ← add offset p.n
  let k ← length bits
  let fit ← eq k width
  if fit then all (checkRow p.n offset bits) p.raw else op false

/-- The verifier for a size-certified input runs the same raw-row program. -/
def verify {s : Nat} (p : Input s) (offset : Nat) (bits : List Bool) : Eval Bool :=
  verifyRows p.toInputRows offset bits

/-- The verifier uses the physical suffix and the parsed satisfiability predicate. -/
theorem verify_value {s : Nat} (p : Input s) (offset : Nat) (bits : List Bool) :
    (verify p offset bits).value = true ↔ bits.length = offset + p.n ∧
      Satisfies p.parsed.formula (fun i => bits[offset + i.val]?.getD false) := by
  have hs : (∀ us ∈ p.raw, (checkRow p.n offset bits us).value = true) ↔
      Satisfies p.parsed.formula (fun i => bits[offset + i.val]?.getD false) := by
    constructor
    · intro h j
      rw [p.formula_get j]
      exact (checkRow_value _ _ _ _ _ (p.raw_nodup (List.getElem_mem _))).mp
        (h _ (List.getElem_mem _))
    · intro h us hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      have h' := h ⟨j, by simpa using hj⟩
      rw [p.formula_get] at h'
      exact (checkRow_value _ _ _ _ _ (p.raw_nodup (List.getElem_mem _))).mpr h'
  simp only [verify, verifyRows, value_bind, length_value, eq_value, add_value]
  by_cases h : bits.length = offset + p.n
  · simp [h, List.all_eq_true, hs]
  · simp [h]

/-- All clause and measurement operations are bounded for any supplied measurement stream. -/
theorem verify_steps {s : Nat} (p : Input s) (offset : Nat) (bits : List Bool) :
    (verify p offset bits).steps ≤ p.n + 3 * bits.length +
      p.raw.length * (64 * (offset + p.n + 1) + 1) + 4 := by
  have he := eq_steps bits.length (offset + p.n)
  have hs := all_steps (checkRow p.n offset bits) p.raw (64 * (offset + p.n + 1))
    fun us hu => checkRow_steps _ _ _ _ (p.triples us hu).le (fun _ h => p.slot_le hu h)
  simp only [verify, verifyRows, steps_bind, length_value, length_steps, add_steps, eq_value, add_value]
  split <;> (try simp only [steps_op]) <;> omega

end SumQLSSat.Classical

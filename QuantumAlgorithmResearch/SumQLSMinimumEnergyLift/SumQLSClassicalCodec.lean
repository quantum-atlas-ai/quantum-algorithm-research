module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSClassical

/-!

# Metered codecs for the SAT controller
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

namespace SumQLSSat.Classical

/-- Group the scanner's output without indexing the field list. -/
def rows : List Nat → Eval (Option (List (List Nat)))
  | [] => op (some [])
  | a :: b :: c :: xs => do
    let _ ← op ()
    let tail ← rows xs
    op (tail.map ([a, b, c] :: ·))
  | _ => op none

/-- Metered grouping agrees with the original codec. -/
@[simp] theorem rows_value (xs : List Nat) : (rows xs).value = clauseRows xs := by
  fun_induction rows <;> simp_all [clauseRows]

/-- Grouping consumes disjoint triples. -/
theorem rows_steps (xs : List Nat) : (rows xs).steps ≤ 2 * xs.length + 1 := by
  fun_induction rows <;> simp_all
  omega

/-- Decode a slot by a unary low-bit scan and range check. -/
def literal (n : Nat) : Nat → Eval (Option (Fin n × Bool))
  | 0 => op none
  | u + 1 => do
    let _ ← op ()
    let h := half u
    let _ ← h
    let r := le (h.value.1 + 1) n
    let _ ← r
    if hr : r.value = true then
      op (some (⟨h.value.1, by simpa [r, Nat.succ_le_iff] using hr⟩, h.value.2))
    else op none

/-- The range-checked literal is exactly the slot in the mathematical parser. -/
@[simp] theorem literal_value (n u : Nat) : (literal n u).value = slot n u := by
  cases u with
  | zero => rfl
  | succ u =>
    simp only [literal, value_bind, slot, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, le_value, half_value, decide_eq_true_eq]
    split <;> split <;> simp_all
    omega

/-- Bounded slot fields take linear time in their unary length and the register width. -/
theorem literal_steps (n u : Nat) : (literal n u).steps ≤ 3 * u + 5 := by
  cases u with
  | zero => simp [literal]
  | succ u =>
    have hh := half_steps u
    have hl := le_steps ((half u).value.1 + 1) n
    have hle : (half u).value.1 ≤ u := by simp; omega
    simp only [literal, steps_bind, steps_op]
    split <;> simp only [steps_op] <;> omega

/-- Collect the nonempty slots of a row, preserving order. -/
def literals (n : Nat) : List Nat → Eval (List (Fin n × Bool))
  | [] => op []
  | u :: us => do
    let _ ← op ()
    let x ← literal n u
    let xs ← literals n us
    op (match x with | none => xs | some v => v :: xs)

/-- The metered row contains the same slots as the unmetered clause. -/
@[simp] theorem literals_value (n : Nat) (us : List Nat) :
    (literals n us).value = us.filterMap (slot n) := by
  induction us with
  | nil => rfl
  | cons u us ih => cases h : slot n u <;> simp [literals, ih, h]

/-- The traversal processes each bounded slot once. -/
theorem literals_steps (n b : Nat) (us : List Nat) (hb : ∀ u ∈ us, u ≤ b) :
    (literals n us).steps ≤ us.length * (3 * b + 7) + 1 := by
  induction us with
  | nil => simp [literals]
  | cons u us ih =>
    have hu := (literal_steps n u).trans (show 3 * u + 5 ≤ 3 * b + 5 by
      have := hb u (by simp)
      omega)
    have hs := ih fun v hv => hb v (by simp [hv])
    simp only [literals, steps_bind, steps_op, List.length_cons, Nat.succ_mul]
    nlinarith

/-- Check address uniqueness on the bounded literal list. -/
def distinct {n : Nat} : List (Fin n × Bool) → Eval Bool
  | [] => op true
  | x :: xs => do
    let _ ← op ()
    let ok ← all (fun y => do
      let same ← eq x.1.val y.1.val
      op (!same)) xs
    if ok then distinct xs else op false

/-- The address test agrees with no duplicates in the support. -/
@[simp] theorem distinct_value {n : Nat} (xs : List (Fin n × Bool)) :
    (distinct xs).value = decide ((xs.map Prod.fst).Nodup) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distinct, value_bind, all_value, value_op, eq_value, List.map_cons,
      List.nodup_cons]
    have h :
        (xs.all fun y => !(x.1.val == y.1.val)) = decide (x.1 ∉ xs.map Prod.fst) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq,
        List.mem_map, not_exists, not_and]
      exact forall_congr' fun y => forall_congr' fun _ => not_congr (Fin.ext_iff.symm.trans eq_comm)
    rw [h]
    by_cases hx : x.1 ∈ xs.map Prod.fst <;> simp [hx, ih]

/-- At most three addresses require only boundedly many unary comparisons. -/
theorem distinct_steps {n : Nat} (xs : List (Fin n × Bool)) (h : xs.length ≤ 3) :
    (distinct xs).steps ≤ 32 * (n + 1) := by
  have aux (ys : List (Fin n × Bool)) :
      (distinct ys).steps ≤ (ys.length + 1) ^ 2 * (n + 2) := by
    induction ys with
    | nil => simp [distinct]
    | cons x ys ih =>
      have ha := all_steps (fun y : Fin n × Bool => do
        let same ← eq x.1.val y.1.val
        op (!same)) ys (n + 1) (by
          intro y _
          simp only [steps_bind, steps_op]
          have := eq_steps x.1.val y.1.val
          have := x.1.isLt
          omega)
      simp only [distinct, steps_bind, steps_op, List.length_cons]
      split <;> (try simp only [steps_op]) <;> nlinarith
  exact (aux xs).trans (by
    have h₁ := Nat.pow_le_pow_left (show xs.length + 1 ≤ 4 by omega) 2
    have h₂ := Nat.mul_le_mul_right (n + 2) h₁
    omega)

/-- Validate a raw row before any packet or circuit operations. -/
def validRow (n : Nat) (us : List Nat) : Eval Bool := do
  let twice ← add n n
  let fit ← all (fun u => le u twice) us
  if fit then
    let ls ← literals n us
    distinct ls
  else op false

/-- The checked predicate is the parser's exact normalization condition. -/
@[simp] theorem validRow_value (n : Nat) (us : List Nat) :
    (validRow n us).value = ((us.all fun u => u ≤ 2 * n) &&
      decide ((us.filterMap fun u => (slot n u).map Prod.fst).Nodup)) := by
  have hm : (us.filterMap (slot n)).map Prod.fst =
      us.filterMap (fun u => (slot n u).map Prod.fst) := by
    rw [List.map_filterMap]
  simp only [validRow, value_bind, add_value, all_value, le_value]
  rw [← Nat.two_mul]
  cases h : (us.all fun u => decide (u ≤ 2 * n)) <;> simp [hm]

/-- A comparison also takes at most the right operand plus one. -/
theorem le_steps_right (a b : Nat) : (le a b).steps ≤ b + 1 := by
  induction b generalizing a with
  | zero => cases a <;> simp [le]
  | succ b ih =>
    cases a with
    | zero => simp [le]
    | succ a => simp [le]; have := ih a; omega

/-- Each triple is validated in time linear in the unary width. -/
theorem validRow_steps (n : Nat) (us : List Nat) (h : us.length ≤ 3) :
    (validRow n us).steps ≤ 96 * (n + 1) := by
  have hall := all_steps (fun u => le u (n + n)) us (n + n + 1)
    (fun u _ => le_steps_right u _)
  simp only [validRow, steps_bind, add_steps, add_value]
  split
  · rename_i hf
    have hs : ∀ u ∈ us, u ≤ n + n := by
      simpa [List.all_eq_true] using hf
    have hl := literals_steps n (n + n) us hs
    have hd := distinct_steps (literals n us).value
      ((by simpa using List.length_filterMap_le (slot n) us : (literals n us).value.length ≤
        us.length).trans h)
    simp only [steps_bind]
    nlinarith
  · simp only [steps_op]
    nlinarith

/-- Verified SAT rows. At execution time this is a width and a list of triples. -/
structure InputRows where
  n : Nat
  raw : List (List Nat)
  triples : ∀ row ∈ raw, row.length = 3
  legal : raw.all (fun us => (us.all fun u => u ≤ 2 * n) &&
    decide ((us.filterMap fun u => (slot n u).map Prod.fst).Nodup)) = true

/-- The clause list interpreted from the normalized raw rows. -/
def InputRows.clauses (p : InputRows) : List (Clause p.n) :=
  p.raw.attach.map fun u => clauseOf p.n u.1 (p.triples _ u.2).le

/-- Parsing also certifies the width and row count against the input bit length. -/
structure Input (size : Nat) extends InputRows where
  n_le : n ≤ size
  m_le : raw.length ≤ size

/-- Interpret the normalized raw rows as the mathematical formula. -/
def Input.parsed {s : Nat} (p : Input s) : ParsedFormula s :=
  ⟨p.n, p.toInputRows.clauses, p.n_le, by simpa [InputRows.clauses] using p.m_le⟩

/-- Interpreter for the fixed SAT input parser. -/
def parse (xs : List Bool) : Eval (Option (Input xs.length)) :=
  let read := scan 0 xs
  read.bind fun _ =>
    match hs : read.value with
    | some (n :: fs) =>
      let group := rows fs
      group.bind fun _ =>
        match hg : group.value with
        | some cs =>
          let valid := all (validRow n) cs
          valid.bind fun _ =>
            if hv : valid.value = true then
              have hb := scanFields_size 0 xs (n :: fs) (by simpa [read] using hs)
              have hl := fields_length_le fs
              have hr := clauseRows_size fs cs (by simpa [group] using hg)
              have hn : n ≤ xs.length := by simp only [List.map_cons,List.sum_cons] at hb; omega
              have hm : cs.length ≤ xs.length := by simp only [List.map_cons,List.sum_cons] at hb; omega
              op (some ⟨⟨n, cs, clauseRows_arity fs cs (by simpa [group] using hg),
                by simpa [valid] using hv⟩, hn, hm⟩)
            else op none
        | none => op none
    | _ => op none

/-- Erasing the interpreter's time returns the original parsed formula. -/
theorem parse_spec (xs : List Bool) :
    (parse xs).value.map Input.parsed = parse3CNF xs := by
  unfold parse
  simp only [Eval.bind]
  split
  · rename_i n fs h
    rw [parse3CNF_scan xs (some (n :: fs)) (by simpa using h)]
    split
    · rename_i cs hc
      rw [parseScanned_rows xs n fs _ (some cs) (by simpa using hc)]
      simp only [parseGrouped, all_value, validRow_value]
      split <;> simp [Input.parsed, InputRows.clauses, *]
    · rename_i hc
      rw [parseScanned_rows xs n fs _ none (by simpa using hc)]
      rfl
  · rename_i h
    have hh : scanFields 0 xs = none ∨ scanFields 0 xs = some [] := by
      cases hs : scanFields 0 xs with
      | none => exact Or.inl rfl
      | some fs =>
        cases fs with
        | nil => exact Or.inr rfl
        | cons n fs => exact False.elim (h n fs ((scan_value _ _).trans hs))
    rcases hh with hh | hh
    · rw [parse3CNF_scan xs none hh]; rfl
    · rw [parse3CNF_scan xs (some []) hh]; rfl

/-- The complete parser has a quadratic bound on every input. -/
theorem parse_steps (xs : List Bool) : (parse xs).steps ≤ 128 * (xs.length + 1) ^ 2 := by
  unfold parse
  simp only [Eval.bind, all_value, validRow_value]
  have ht := scan_steps 0 xs
  split
  · rename_i n fs h
    have hh := scanFields_size 0 xs (n :: fs) (by simpa using h)
    have hf := fields_length_le fs
    simp only [List.map_cons, List.sum_cons] at hh
    have hr := rows_steps fs
    split
    · rename_i cs he
      have he' : clauseRows fs = some cs := by simpa using he
      have hsize := clauseRows_size fs cs he'
      have hv := all_steps (validRow n) cs (96 * (n + 1)) (fun u hu =>
        validRow_steps n u (clauseRows_arity fs cs he' u hu).le)
      have hdim : n ≤ xs.length ∧ cs.length ≤ xs.length := by omega
      have hm := Nat.mul_le_mul hdim.2 (show 96 * (n + 1) + 1 ≤
        96 * (xs.length + 1) + 1 by omega)
      split <;> simp only [steps_op] <;> nlinarith
    · simp only [steps_op]
      nlinarith
  · simp only [steps_op]
    nlinarith

/-- Interpret gate records one triple at a time. The opcode inspection is a
finite dispatch that examines at most five leading unary cells. -/
def gates : List Nat → Eval (Option (List FiniteGateCode))
  | [] => op (some [])
  | c :: a :: b :: xs => do
    let g ← op (gateRecord a b c)
    match g with
    | none => op none
    | some g =>
      let tail ← gates xs
      op (tail.map (g :: ·))
  | _ => op none

/-- Gate decoding retains the exact finite instruction list. -/
@[simp] theorem gates_value (fs : List Nat) : (gates fs).value = gateRows fs := by
  fun_induction gates with
  | case2 c a b xs ih => cases h : gateRecord a b c <;> simp_all [gateRows]
  | _ => simp_all [gateRows]

/-- A gate scan touches a constant number of cells per triple. -/
theorem gates_steps (fs : List Nat) : (gates fs).steps ≤ 2 * fs.length + 1 := by
  fun_induction gates with
  | case2 c a b xs ih => cases h : gateRecord a b c <;> simp_all <;> omega
  | _ => simp_all

/-- Read compiler workspace and native instructions from its emitted stream. -/
def decode (out : List Bool) : Eval (Option (Nat × List FiniteGateCode)) := do
  let fields ← scan 0 out
  match fields with
  | some (a :: fs) =>
    let gs ← gates fs
    op (gs.map (a, ·))
  | _ => op none

/-- The actual decoder uses the same reply as the compiler contract. -/
@[simp] theorem decode_value (out : List Bool) : (decode out).value = decodeLiftWord out := by
  unfold decode decodeLiftWord
  simp only [value_bind, scan_value]
  split <;> simp_all

/-- Decoding is linear in the number of emitted unary bits. -/
theorem decode_steps (out : List Bool) : (decode out).steps ≤ 4 * out.length + 3 := by
  simp only [decode, steps_bind, scan_value]
  have h := scan_steps 0 out
  split
  · rename_i a fs hf
    have hsize := scanFields_size 0 out (a :: fs) hf
    have hl := fields_length_le fs
    have hg := gates_steps fs
    simp only [steps_bind, steps_op, List.map_cons, List.sum_cons] at *
    omega
  · simp only [steps_op]
    omega

/-- Generate consecutive addressed Hadamards using a unary cursor. -/
def hadamards (start : Nat) : Nat → Eval (List FiniteGateCode)
  | 0 => op []
  | n + 1 => do
    let next ← op (start + 1)
    let tail ← hadamards next n
    op (.h start :: tail)

/-- The generated word is the actual Walsh decoder. -/
@[simp] theorem hadamards_value (start n : Nat) :
    (hadamards start n).value = squareRootDecoderWord start n := by
  have hw (a b : Nat) : squareRootDecoderWord a b =
      List.ofFn (fun i : Fin b => FiniteGateCode.h (a + i.val)) := by
    simp [squareRootDecoderWord, hadamardCodes, List.map_ofFn, Function.comp_def, Fin.val_natAdd]
  induction n generalizing start with
  | zero => simp [hadamards, hw]
  | succ n ih =>
    simp [hadamards, ih, hw, List.ofFn_succ]
    funext i
    simp only [FiniteGateCode.h.injEq]
    omega

/-- One addressed instruction is constructed per wire. -/
@[simp] theorem hadamards_steps (start n : Nat) : (hadamards start n).steps = 2 * n + 1 := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [hadamards, ih]; omega

/-- Append the actual native decoder after the compiler's original word. -/
def splice (start n : Nat) (gs : List FiniteGateCode) : Eval (List FiniteGateCode) := do
  let hs ← hadamards start n
  append hs gs

/-- The spliced word preserves the order and addresses of the native decoder. -/
@[simp] theorem splice_value (start n : Nat) (gs : List FiniteGateCode) :
    (splice start n gs).value = gs ++ squareRootDecoderWord start n := by
  simp [splice]

/-- The splice pays for constructing the decoder and walking the preceding word. -/
@[simp] theorem splice_steps (start n : Nat) (gs : List FiniteGateCode) :
    (splice start n gs).steps = 2 * n + 2 * gs.length + 2 := by
  simp [splice]; omega

end SumQLSSat.Classical

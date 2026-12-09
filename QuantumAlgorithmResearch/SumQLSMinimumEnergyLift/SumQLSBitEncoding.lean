module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSBitStack
public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATComplexity
import Mathlib.Data.Finset.Sort

/-!

# Concrete bit-string formats for the SAT reduction

A natural-number field uses a unary payload and one zero delimiter. The format
bounds register widths even on malformed inputs. Each normalized clause is a row
of three slots; a zero means absent and a positive slot encodes an address and
its falsifying bit. Successful inputs describe normalized clauses with distinct
addresses, at most three literals per clause, and a width field before the clauses.
A conventional CNF can remove redundant literals and tautological clauses before
serialization.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

namespace SumQLSSat

/-- Prefix-free natural field over the two-symbol alphabet. -/
def bitField (n : Nat) : List Bool := List.replicate n true ++ [false]

/-- Decode natural fields by a single left-to-right scan. A final unterminated
field rejects the input. -/
def scanFields (pending : Nat) : List Bool → Option (List Nat)
  | [] => if pending = 0 then some [] else none
  | true :: xs => scanFields (pending + 1) xs
  | false :: xs => (scanFields 0 xs).map (pending :: ·)

/-- Each decoded natural consumes its unary payload and its delimiter. -/
theorem scanFields_size (p : Nat) (xs : List Bool) (fs : List Nat)
    (h : scanFields p xs = some fs) : (fs.map (· + 1)).sum = p + xs.length := by
  induction xs generalizing p fs with
  | nil =>
    simp only [scanFields] at h
    split at h
    · simp_all
    · simp at h
  | cons b xs ih =>
    cases b
    · cases he : scanFields 0 xs with
      | none => simp [scanFields, he] at h
      | some gs =>
        simp only [scanFields, he, Option.map_some, Option.some.injEq] at h
        subst fs
        have hs := ih 0 gs he
        simp only [List.map_cons, List.sum_cons, List.length_cons] at *
        omega
    · have hs := ih (p + 1) fs h
      simp only [List.length_cons]
      omega

/-- The scanner reads back a stream of complete natural fields. -/
theorem scanFields_field (p k : Nat) (xs : List Bool) :
    scanFields p (bitField k ++ xs) = (scanFields 0 xs).map ((p + k) :: ·) := by
  induction k generalizing p with
  | zero => simp [bitField, scanFields]
  | succ k ih =>
    simp only [bitField, List.replicate_succ, List.cons_append, scanFields]
    have he : p + 1 + k = p + (k + 1) := by omega
    simpa only [bitField, he] using ih (p + 1)

/-- A list of slots grouped into triples. Incomplete triples are invalid. -/
def clauseRows : List Nat → Option (List (List Nat))
  | [] => some []
  | a :: b :: c :: xs => (clauseRows xs).map ([a, b, c] :: ·)
  | _ => none

/-- Grouping triples consumes exactly three natural fields per clause. -/
theorem clauseRows_size (fs : List Nat) (cs : List (List Nat))
    (h : clauseRows fs = some cs) : fs.length = 3 * cs.length := by
  fun_induction clauseRows generalizing cs with
  | case1 => simp_all
  | case2 a b c xs ih =>
    cases he : clauseRows xs with
    | none => simp [he] at h
    | some ds =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst cs
      have hh := ih ds he
      simp only [List.length_cons] at *
      omega
  | case3 => simp_all

/-- Decode one literal slot. Zero denotes the absent slot. -/
def slot (n : Nat) (u : Nat) : Option (Fin n × Bool) :=
  if u = 0 then none else
  let i := (u - 1) / 2
  if hi : i < n then some (⟨i, hi⟩, (u - 1) % 2 == 1) else none

/-- Normalize a bounded list of literals into a support and a falsifying pattern. -/
def clauseOf (n : Nat) (us : List Nat) (h : us.length ≤ 3) : Clause n :=
  let ps := us.filterMap (slot n)
  { support := ps.toFinset.image Prod.fst
    badBit := fun i => ((ps.find? fun p => p.1 == i.1).map Prod.snd).getD false
    arity := (Finset.card_image_le).trans
      ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans h)) }

/-- The complete, normalized input, with dimensional bounds certified by the decoder. -/
structure ParsedFormula (size : Nat) where
  n : Nat
  clauses : List (Clause n)
  n_le : n ≤ size
  m_le : clauses.length ≤ size

/-- Every successfully grouped row has exactly three fields. -/
theorem clauseRows_arity (fs : List Nat) (cs : List (List Nat))
    (h : clauseRows fs = some cs) : ∀ us ∈ cs, us.length = 3 := by
  fun_induction clauseRows generalizing cs with
  | case1 => simp_all
  | case2 a b c xs ih =>
    cases he : clauseRows xs with
    | none => simp [he] at h
    | some ds =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst cs
      simpa using ih ds he
  | case3 => simp_all

/-- The field payload is at least its field count. -/
theorem fields_length_le (fs : List Nat) : fs.length ≤ (fs.map (· + 1)).sum := by
  induction fs with
  | nil => simp
  | cons k ks ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Validate and interpret the grouped rows. The scan witnesses certify dimensions. -/
def parseGrouped (xs : List Bool) (n : Nat) (fs : List Nat)
    (h : scanFields 0 xs = some (n :: fs)) (rs : Option (List (List Nat)))
    (hr : clauseRows fs = rs) : Option (ParsedFormula xs.length) :=
  match rs with
  | some rows =>
    if rows.all (fun us => (us.all (fun u => u ≤ 2 * n)) &&
        decide ((us.filterMap fun u => (slot n u).map Prod.fst).Nodup)) then
      have hs := scanFields_size 0 xs (n :: fs) h
      have hl := fields_length_le fs
      have hm := clauseRows_size fs rows hr
      have hn : n ≤ xs.length := by simp only [List.map_cons, List.sum_cons] at hs; omega
      have hm' : rows.length ≤ xs.length := by
        simp only [List.map_cons, List.sum_cons] at hs
        omega
      some ⟨n, rows.attach.map (fun u =>
        clauseOf n u.1 (clauseRows_arity fs rows hr _ u.2).le),
        hn, by simpa using hm'⟩
    else none
  | none => none

/-- Interpret the scan result with its input-length witness. -/
def parseScanned (xs : List Bool) (result : Option (List Nat))
    (h : scanFields 0 xs = result) : Option (ParsedFormula xs.length) :=
  match result with
  | some (n :: fs) => parseGrouped xs n fs h (clauseRows fs) rfl
  | _ => none

/-- Decode a bit string without a search over assignments. An out-of-range
literal or a missing dimension field rejects the input. -/
def parse3CNF (xs : List Bool) : Option (ParsedFormula xs.length) :=
  parseScanned xs (scanFields 0 xs) rfl

/-- An independently known scan result may be substituted before interpretation. -/
theorem parse3CNF_scan (xs : List Bool) (r : Option (List Nat)) (h : scanFields 0 xs = r) :
    parse3CNF xs = parseScanned xs r h := by
  subst r
  rfl

/-- An independently known grouping may be substituted before the row check. -/
theorem parseScanned_rows (xs : List Bool) (n : Nat) (fs : List Nat)
    (h : scanFields 0 xs = some (n :: fs)) (rows : Option (List (List Nat)))
    (hr : clauseRows fs = rows) :
    parseScanned xs (some (n :: fs)) h = parseGrouped xs n fs h rows hr := by
  subst rows
  rfl

/-- The formula represented by the parsed clause list. -/
def ParsedFormula.formula {size : Nat} (p : ParsedFormula size) :
    Formula p.n p.clauses.length := fun j => p.clauses[j]

/-- Decode the finite native gate opcode and its addresses. -/
def gateRecord (a b : Nat) : Nat → Option FiniteGateCode
  | 0 => some (.h a)
  | 1 => some (.x a)
  | 2 => some (.t a)
  | 3 => some (.tdg a)
  | 4 => some (.cx a b)
  | _ => none

/-- A compiled gate word has triples (opcode, address 1, address 2). -/
def gateRows : List Nat → Option (List FiniteGateCode)
  | [] => some []
  | op :: a :: b :: xs => (gateRecord a b op).bind fun g => (gateRows xs).map (g :: ·)
  | _ => none

/-- Output decoding is deterministic and accepts only complete records. -/
def decodeLiftWord (bs : List Bool) : Option (Nat × List FiniteGateCode) :=
  match scanFields 0 bs with
  | some (a :: fs) => (gateRows fs).map (a, ·)
  | _ => none

/-- The decoded gate count cannot exceed the number of natural fields read. -/
theorem gateRows_length (fs : List Nat) (gs : List FiniteGateCode)
    (h : gateRows fs = some gs) : gs.length ≤ fs.length := by
  fun_induction gateRows generalizing gs with
  | case1 => simp_all
  | case2 op a b xs ih =>
    cases hg : gateRecord a b op with
    | none => simp [hg] at h
    | some g =>
      cases he : gateRows xs with
      | none => simp [hg, he] at h
      | some ws =>
        simp only [hg, he, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst gs
        have hh := ih ws he
        simp only [List.length_cons]
        omega
  | case3 => simp_all

/-- A gate list and its workspace are physically present in the binary reply. -/
theorem decodeLiftWord_size (bs : List Bool) (a : Nat) (gs : List FiniteGateCode)
    (h : decodeLiftWord bs = some (a, gs)) : a + gs.length ≤ bs.length := by
  unfold decodeLiftWord at h
  cases hs : scanFields 0 bs with
  | none => simp [hs] at h
  | some fs =>
    cases fs with
    | nil => simp [hs] at h
    | cons w fs =>
      cases hg : gateRows fs with
      | none => simp [hs, hg] at h
      | some ws =>
        have hh := scanFields_size 0 bs (w :: fs) hs
        have hn := fields_length_le fs
        have hl := gateRows_length fs ws hg
        simp only [hs, hg, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.map_cons, List.sum_cons] at hh
        omega

end SumQLSSat

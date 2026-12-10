module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FloatingHarmonic
public import Init.Data.Vector.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!

# Floating harmonic updates on a shared sampled occurrence history
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- One occurrence has a positive floating word and its exact rational
counterpart. The same sampled address is used by both calculations. -/
structure FloatPair (p : ℕ) where
  rounded : ConductanceFloat p
  exactWeight : ℚ

def FloatPair.close {p : ℕ} (x : FloatPair p) (l : ℝ) : Prop :=
  l * (x.exactWeight : ℝ) ≤ x.rounded.value ∧ x.rounded.value ≤ (x.exactWeight : ℝ)

/-- Add a newly sampled occurrence by the finite floating operation and
the corresponding rational harmonic formula. -/
def FloatPair.combine {p : ℕ} (x y : FloatPair p) : FloatPair p where
  rounded := ConductanceFloat.harmonic x.rounded y.rounded
  exactWeight := x.exactWeight * y.exactWeight / (x.exactWeight + y.exactWeight)

/-- The graph's already rounded occurrences lose one more factor during
the next harmonic update. -/
theorem FloatPair.combine_close {p : ℕ} (x y : FloatPair p) (l : ℝ) (hl : 0 < l) (hp : 2 ≤ p)
    (hx : x.close l) (hy : y.close l) :
    (x.combine y).close (ConductanceFloat.retention p * l) := by
  have hx' : 0 ≤ (x.exactWeight : ℝ) :=
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans hx.2
  have hy' : 0 ≤ (y.exactWeight : ℝ) :=
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans hy.2
  obtain ⟨hL, hU⟩ := harmonicConductance_sandwich hx' hy' hl zero_lt_one
    hx.1 hy.1 (by simpa only [one_mul] using hx.2) (by simpa only [one_mul] using hy.2)
  have h := ConductanceFloat.harmonic_relative x.rounded y.rounded
  simp only [close, combine, Rat.cast_div, Rat.cast_mul, Rat.cast_add]
  refine ⟨?_, h.2.trans (by simpa only [one_mul, harmonicConductance] using hU)⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hL (ConductanceFloat.retention_pos hp).le).trans h.1

/-- A tape of sampled occurrence addresses. The pair at each update can
address any original or newly generated occurrence in the current table. -/
inductive HarmonicTape : ℕ → Type
  | done {n : ℕ} : HarmonicTape n
  | sample {n : ℕ} (left right : Fin n) (remaining : HarmonicTape (n + 1)) : HarmonicTape n

namespace HarmonicTape

variable {n p : ℕ}

/-- Table size after retaining all generated occurrences. Used as the
output type, without scanning a list at runtime. -/
def finalSize : {n : ℕ} → HarmonicTape n → ℕ
  | n, .done => n
  | _, .sample _ _ rest => finalSize rest

def steps : {n : ℕ} → HarmonicTape n → ℕ
  | _, .done => 0
  | _, .sample _ _ rest => steps rest + 1

/-- Execute the exact and floating arithmetic on precisely the same
chronological references. The count charges two addressed reads and
one appended occurrence at each sample. -/
def execute : {n : ℕ} → (s : HarmonicTape n) → Vector (FloatPair p) n →
    Vector (FloatPair p) s.finalSize × ℕ
  | _, .done, table => (table, 0)
  | _, .sample i j rest, table =>
    let next := table.push (table[i].combine table[j])
    let (out, count) := execute rest next
    (out, count + 3)

/-- The precision loss depends only on the number of executed updates.
The theorem covers tapes whose later references use earlier output
occurrences and also protects the original rows. -/
theorem execute_close (s : HarmonicTape n) (table : Vector (FloatPair p) n) (hp : 2 ≤ p)
    (l : ℝ) (hl : 0 < l) (hClose : ∀ i : Fin n, table[i].close l) :
    ∀ i : Fin s.finalSize, (s.execute table).1[i].close (ConductanceFloat.retention p ^ s.steps * l) := by
  let ρ := ConductanceFloat.retention p
  have hρ : 0 < ρ := ConductanceFloat.retention_pos hp
  have hρ₁ : ρ ≤ 1 := sub_le_self _ (by positivity)
  induction s generalizing l with
  | done =>
    intro i
    change table[i].close (ConductanceFloat.retention p ^ 0 * l)
    rw [pow_zero, one_mul]
    exact hClose i
  | @sample m a b rest ih =>
    let pair := table[a].combine table[b]
    let next := table.push pair
    have hNext (j : Fin (_ + 1)) : next[j].close (ρ * l) := by
      by_cases hj : j.val < m
      · change (table.push pair)[j.val].close _
        rw [Vector.getElem_push_lt hj]
        obtain ⟨hLo, hHi⟩ := hClose ⟨j.val, hj⟩
        have h0 : 0 ≤ (table[j.val].exactWeight : ℝ) :=
          (mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans hHi
        have hh : ρ * l ≤ l := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ₁ hl.le
        exact ⟨(mul_le_mul_of_nonneg_right hh h0).trans hLo, hHi⟩
      · have hLast : j.val = m := by have hJ := j.isLt; omega
        have hFin : j = Fin.last m := Fin.ext hLast
        subst j
        change (table.push pair)[m].close _
        rw [Vector.getElem_push_eq]
        exact FloatPair.combine_close table[a] table[b] l hl hp (hClose a) (hClose b)
    intro i
    change (rest.execute next).1[i].close (ρ ^ (rest.steps + 1) * l)
    rw [pow_succ, mul_assoc]
    exact ih next (ρ * l) (mul_pos hρ hl) hNext i

/-- A common exponent floor loses at most one unit at each update, and a
common upper bound is preserved. These interval bounds are set before
the tape or the input records are fixed. -/
theorem execute_exponents (s : HarmonicTape n) (table : Vector (FloatPair p) n) (lo hi : ℤ)
    (hRange : ∀ i : Fin n, lo ≤ table[i].rounded.exponent ∧ table[i].rounded.exponent ≤ hi) :
    ∀ i : Fin s.finalSize,
      lo - s.steps ≤ ((s.execute table).1[i]).rounded.exponent ∧
      ((s.execute table).1[i]).rounded.exponent ≤ hi := by
  induction s generalizing lo with
  | done =>
    intro i
    change lo - 0 ≤ table[i].rounded.exponent ∧ table[i].rounded.exponent ≤ hi
    rw [sub_zero]
    exact hRange i
  | @sample m a b rest ih =>
    let pair := table[a].combine table[b]
    let next := table.push pair
    have hNext (j : Fin (_ + 1)) : lo - 1 ≤ next[j].rounded.exponent ∧ next[j].rounded.exponent ≤ hi := by
      by_cases hj : j.val < m
      · change lo - 1 ≤ (table.push pair)[j.val].rounded.exponent ∧
          (table.push pair)[j.val].rounded.exponent ≤ hi
        rw [Vector.getElem_push_lt hj]
        have hh := hRange ⟨j.val, hj⟩
        exact ⟨(by omega : lo - 1 ≤ lo).trans hh.1, hh.2⟩
      · have hLast : j.val = m := by have hJ := j.isLt; omega
        have hFin : j = Fin.last m := Fin.ext hLast
        subst j
        change lo - 1 ≤ (table.push pair)[m].rounded.exponent ∧ (table.push pair)[m].rounded.exponent ≤ hi
        rw [Vector.getElem_push_eq]
        have hExp := ConductanceFloat.harmonic_exponent table[a].rounded table[b].rounded
        have hL := le_min (hRange a).1 (hRange b).1
        have hU := (min_le_left table[a].rounded.exponent table[b].rounded.exponent).trans (hRange a).2
        exact ⟨(sub_le_sub_right hL 1).trans hExp.1, hExp.2.trans hU⟩
    intro i
    obtain ⟨hLow, hHigh⟩ := ih next (lo - 1) hNext i
    refine ⟨?_, hHigh⟩
    change lo - ((rest.steps + 1 : ℕ) : ℤ) ≤ (rest.execute next).1[i].rounded.exponent
    have hEq : lo - ((rest.steps + 1 : ℕ) : ℤ) = lo - 1 - (rest.steps : ℤ) := by omega
    rwa [hEq]

/-- Exact addressed accesses for the literal fixed-point operation tape. -/
theorem execute_accesses (s : HarmonicTape n) (table : Vector (FloatPair p) n) :
    (s.execute table).2 = 3 * s.steps := by
  induction s with
  | done => rfl
  | sample a b rest ih => simp [execute, steps, ih, Nat.mul_succ]

end HarmonicTape

/-- The runtime record contains only two bounded words. The exact rational
counterpart appears in the proof of refinement. -/
structure PackedConductance (p q : ℕ) where
  mantissa : BitVec (p + 1)
  exponent : BitVec (q + 1)
  normalized : 2 ^ p ≤ mantissa.toNat

def PackedConductance.decode {p q : ℕ} (x : PackedConductance p q) : ConductanceFloat p :=
  ⟨x.mantissa, x.exponent.toInt, x.normalized⟩

def PackedConductance.encode {p : ℕ} (q : ℕ) (x : ConductanceFloat p) : PackedConductance p q :=
  ⟨x.mantissa, BitVec.ofInt (q + 1) x.exponent, x.normalized⟩

theorem PackedConductance.decode_encode {p q : ℕ} (x : ConductanceFloat p)
    (hL : -((2 : ℤ) ^ q) ≤ x.exponent) (hU : x.exponent < (2 : ℤ) ^ q) :
    (PackedConductance.encode q x).decode = x := by
  cases x
  unfold decode encode
  rw [BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) hL hU]

namespace HarmonicTape

variable {n p q : ℕ}

/-- Execute the fixed-word recurrence on the same occurrence addresses.
The result writes the checked exponent to a word at every update. -/
def executePacked : {n : ℕ} → (s : HarmonicTape n) → Vector (PackedConductance p q) n →
    Vector (PackedConductance p q) s.finalSize × ℕ
  | _, .done, table => (table, 0)
  | _, .sample i j rest, table =>
    let update := ConductanceFloat.harmonic table[i].decode table[j].decode
    let (out, count) := executePacked rest (table.push (PackedConductance.encode q update))
    (out, count + 3)

private theorem paired_push {A B : Type} (left : Vector A n) (right : Vector B n)
    (a : A) (b : B) (P : A → B → Prop)
    (old : ∀ i : Fin n, P left[i] right[i]) (new : P a b) :
    ∀ i : Fin (n + 1), P (left.push a)[i] (right.push b)[i] := by
  intro i
  by_cases hi : i.val < n
  · change P (left.push a)[i.val] (right.push b)[i.val]
    rw [Vector.getElem_push_lt hi, Vector.getElem_push_lt hi]
    exact old ⟨i.val, hi⟩
  · have hLast : i = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi))
    subst i
    change P (left.push a)[n] (right.push b)[n]
    rw [Vector.getElem_push_eq, Vector.getElem_push_eq]
    exact new

/-- Preallocate the exponent word from the input range and a depth bound.
Every physical write then has the same value as the shadow update. -/
theorem executePacked_refines (s : HarmonicTape n) (words : Vector (PackedConductance p q) n)
    (shadow : Vector (FloatPair p) n) (lo hi : ℤ)
    (hL : -((2 : ℤ) ^ q) ≤ lo - s.steps) (hU : hi < (2 : ℤ) ^ q)
    (hDec : ∀ i : Fin n, words[i].decode = shadow[i].rounded)
    (hExp : ∀ i : Fin n, lo ≤ shadow[i].rounded.exponent ∧ shadow[i].rounded.exponent ≤ hi) :
    (∀ i : Fin s.finalSize, (s.executePacked words).1[i].decode = (s.execute shadow).1[i].rounded) ∧
      (s.executePacked words).2 = 3 * s.steps := by
  induction s generalizing lo with
  | done => exact ⟨hDec, rfl⟩
  | @sample m a b rest ih =>
    let record := shadow[a].combine shadow[b]
    let update := ConductanceFloat.harmonic words[a].decode words[b].decode
    let nextWords := words.push (PackedConductance.encode q update)
    let nextShadow := shadow.push record
    have hUpdate : update = record.rounded := by
      change ConductanceFloat.harmonic words[a].decode words[b].decode =
        ConductanceFloat.harmonic shadow[a].rounded shadow[b].rounded
      rw [hDec a, hDec b]
    have hRecord : lo - 1 ≤ record.rounded.exponent ∧ record.rounded.exponent ≤ hi := by
      have he := ConductanceFloat.harmonic_exponent shadow[a].rounded shadow[b].rounded
      exact ⟨(sub_le_sub_right (le_min (hExp a).1 (hExp b).1) 1).trans he.1,
        he.2.trans ((min_le_left _ _).trans (hExp a).2)⟩
    have hFloor : -((2 : ℤ) ^ q) ≤ lo - 1 - rest.steps := by
      change -((2 : ℤ) ^ q) ≤ lo - ((rest.steps + 1 : ℕ) : ℤ) at hL
      have he : lo - 1 - (rest.steps : ℤ) = lo - ((rest.steps + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rwa [← he] at hL
    have hlo : -((2 : ℤ) ^ q) ≤ record.rounded.exponent :=
      hFloor.trans ((sub_le_self (lo - 1) (Int.natCast_nonneg rest.steps)).trans hRecord.1)
    have hPack : (PackedConductance.encode q update).decode = record.rounded := by
      rw [hUpdate]
      exact PackedConductance.decode_encode record.rounded hlo (hRecord.2.trans_lt hU)
    have hPush := paired_push words shadow (PackedConductance.encode q update) record
      (fun x y => x.decode = y.rounded ∧ lo - 1 ≤ y.rounded.exponent ∧ y.rounded.exponent ≤ hi)
      (fun i => ⟨hDec i, (sub_le_self lo Int.one_nonneg).trans (hExp i).1, (hExp i).2⟩)
      ⟨hPack, hRecord⟩
    obtain ⟨hOut, hCount⟩ := ih nextWords nextShadow (lo - 1) hFloor (fun i => (hPush i).1)
      (fun i => (hPush i).2)
    refine ⟨hOut, ?_⟩
    change (rest.executePacked nextWords).2 + 3 = 3 * (rest.steps + 1)
    rw [hCount, Nat.mul_add, Nat.mul_one]

/-- Every generated word follows the rational shadow with a precision
guarantee uniform over admitted input words and shared histories. -/
theorem executePacked_accuracy (s : HarmonicTape n) (words : Vector (PackedConductance p q) n)
    (shadow : Vector (FloatPair p) n) (lo hi : ℤ)
    (hL : -((2 : ℤ) ^ q) ≤ lo - s.steps) (hU : hi < (2 : ℤ) ^ q)
    (hDec : ∀ i : Fin n, words[i].decode = shadow[i].rounded)
    (hExp : ∀ i : Fin n, lo ≤ shadow[i].rounded.exponent ∧ shadow[i].rounded.exponent ≤ hi)
    (hp : 2 ≤ p) (l : ℝ) (hl : 0 < l) (hClose : ∀ i : Fin n, shadow[i].close l) :
    (∀ i : Fin s.finalSize,
      let rounded := (s.executePacked words).1[i].decode
      let weight := ((s.execute shadow).1[i].exactWeight : ℝ)
      ConductanceFloat.retention p ^ s.steps * l * weight ≤ rounded.value ∧ rounded.value ≤ weight) ∧
      (s.executePacked words).2 = 3 * s.steps := by
  obtain ⟨hOut, hCount⟩ := s.executePacked_refines words shadow lo hi hL hU hDec hExp
  refine ⟨fun i => ?_, hCount⟩
  change ConductanceFloat.retention p ^ s.steps * l * ((s.execute shadow).1[i].exactWeight : ℝ) ≤
    (s.executePacked words).1[i].decode.value ∧
    (s.executePacked words).1[i].decode.value ≤ ((s.execute shadow).1[i].exactWeight : ℝ)
  rw [hOut i]
  exact s.execute_close shadow hp l hl hClose i

end HarmonicTape
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

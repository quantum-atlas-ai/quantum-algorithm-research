module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSBitEncoding
import Mathlib.Data.Finset.Sort

/-!

# Executable dyadic encoding of the Sum-QLS instances

The header stores the dimensions, both dyadic exponents, and the sparse RHS
index zero. The spectrum promise is [q / 2^shift, q + q / 2^shift], so the
two endpoints share the shift field. Each local matrix is sent as the
two-bit entries of a fixed size table, with a support list selecting the
physical wires. Every entry denotes a signed sum of two dyadics.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators

namespace SumQLSSat

/-- Read a three-bit table address on the ordered support. -/
def tablePattern {n : Nat} (c : Clause n) (u : Nat) (i : c.support) : Bool :=
  u.testBit (c.support.sort.idxOf i.1)

/-- Compute the parity of the negative factors of the rank-one local entry. -/
def tableSign {n : Nat} (c : Clause n) (a b : c.support → Bool) : Int :=
  ∏ i : c.support, if (a i ^^ b i) && c.badBit i then -1 else 1

/-- The sign is always plus or minus one. -/
theorem tableSign_cases {n : Nat} (c : Clause n) (a b : c.support → Bool) :
    tableSign c a b = 1 ∨ tableSign c a b = -1 := by
  unfold tableSign
  refine Finset.prod_induction _ (fun z : Int => z = 1 ∨ z = -1) ?_ ?_ ?_
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · exact Or.inl rfl
  · intro i _
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The diagonal bit and sign bit encode a local entry without rounding. -/
def tableEntry {n : Nat} (c : Clause n) (a b : c.support → Bool) : List Bool :=
  [decide (∀ i : c.support, a i = b i), decide (tableSign c a b = -1)]

/-- Read a dyadic mantissa from the two stored bits. -/
def entryMantissa (e : Nat) (bits : List Bool) : Int :=
  (if bits[0]?.getD false then 1 else 0) +
    (if bits[1]?.getD false then -1 else 1) * (2 : Int) ^ e

/-- An encoded entry is exactly the mantissa of the term used in the lift proof. -/
theorem tableEntry_mantissa {n : Nat} (q : Nat) (c : Clause n) (a b : c.support → Bool) :
    entryMantissa (shiftExponent n q - c.support.card) (tableEntry c a b) =
      localMantissa q c a b := by
  have hab : (∀ i : c.support, a i = b i) ↔ a = b := ⟨funext, fun h i => congrFun h i⟩
  have hs := tableSign_cases c a b
  unfold entryMantissa tableEntry localMantissa
  change (if decide (∀ i : c.support, a i = b i) then 1 else 0) +
    (if decide (tableSign c a b = -1) then -1 else 1) * (2 : Int) ^
      (shiftExponent n q - c.support.card) =
    (if a = b then 1 else 0) + tableSign c a b *
      (2 : Int) ^ (shiftExponent n q - c.support.card)
  simp only [decide_eq_true_eq, hab]
  rcases hs with hs | hs <;> simp [hs]

/-- Row-major two-bit entries in the padded eight-by-eight local table. -/
def localTable {n : Nat} (c : Clause n) : List (List Bool) :=
  List.ofFn fun i : Fin 64 =>
    tableEntry c (tablePattern c (i.val / 8)) (tablePattern c (i.val % 8))

/-- Emit a table row with the support in ascending address order. -/
def localPacket {n : Nat} (c : Clause n) : List Bool :=
  bitField c.support.card ++ c.support.sort.flatMap (fun i => bitField i.val) ++
    (localTable c).flatten

/-- Every supported pattern has an address in the padded table. -/
theorem tablePattern_covers {n : Nat} (c : Clause n) (s : c.support → Bool) :
    ∃ i < 8, tablePattern c i = s := by
  let pick (j : Nat) : Bool :=
    if h : j < c.support.sort.length then
      s ⟨c.support.sort[j], (Finset.mem_sort _).mp (List.getElem_mem h)⟩
    else false
  let addr : Bool → Bool → Bool → Nat := fun b₀ b₁ b₂ =>
    (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0)
  have hlt (b₀ b₁ b₂ : Bool) : addr b₀ b₁ b₂ < 8 := by
    cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  have hbit (b₀ b₁ b₂ : Bool) (j : Nat) (hj : j < 3) :
      (addr b₀ b₁ b₂).testBit j = if j = 0 then b₀ else if j = 1 then b₁ else b₂ := by
    interval_cases j <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  refine ⟨addr (pick 0) (pick 1) (pick 2), hlt _ _ _, funext fun i => ?_⟩
  have hi : c.support.sort.idxOf i.val < c.support.sort.length :=
    List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr i.property)
  have hlen : c.support.sort.length ≤ 3 := by simpa only [Finset.length_sort] using c.arity
  have hidx : c.support.sort.idxOf i.val < 3 := hi.trans_le hlen
  have hget : pick (c.support.sort.idxOf i.val) = s i := by
    unfold pick
    rw [dite_eq_left hi]
    congr 1
    exact Subtype.ext (List.getElem_idxOf hi)
  unfold tablePattern
  rw [hbit _ _ _ _ hidx, ← hget]
  generalize c.support.sort.idxOf i.val = j at hidx ⊢
  interval_cases j <;> simp

/-- Reading a stored table address for two supported patterns gives their exact local mantissa. -/
theorem localTable_mantissa {n : Nat} (q : Nat) (c : Clause n) (a b : c.support → Bool) :
    ∃ i : Fin 64, entryMantissa (shiftExponent n q - c.support.card)
      ((localTable c)[i.val]'(by simp [localTable])) = localMantissa q c a b := by
  obtain ⟨u, hu, ha⟩ := tablePattern_covers c a
  obtain ⟨v, hv, hb⟩ := tablePattern_covers c b
  refine ⟨⟨8 * u + v, by omega⟩, ?_⟩
  have hdiv : (8 * u + v) / 8 = u := by omega
  have hmod : (8 * u + v) % 8 = v := by omega
  change entryMantissa _ ((List.ofFn fun i : Fin 64 =>
    tableEntry c (tablePattern c (i.val / 8)) (tablePattern c (i.val % 8)))[8 * u + v]'(by
    simp only [List.length_ofFn]
    omega)) = _
  rw [List.getElem_ofFn]
  change entryMantissa _ (tableEntry c
    (tablePattern c ((8 * u + v) / 8)) (tablePattern c ((8 * u + v) % 8))) = _
  rw [hdiv, hmod, ha, hb]
  exact tableEntry_mantissa q c a b

/-- Each packet contains at most three addresses, one arity field, and 128 table bits. -/
theorem localPacket_length {n : Nat} (c : Clause n) :
    (localPacket c).length ≤ 3 * n + 132 := by
  have hi : ∀ (xs : List (Fin n)),
      (xs.flatMap (fun i => bitField i.val)).length ≤ xs.length * n := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hj := i.isLt
      simp only [List.flatMap_cons, List.length_append, bitField, List.length_replicate,
        List.length_cons, List.length_nil, Nat.succ_mul] at *
      omega
  have hcard := c.arity
  have hvars := hi c.support.sort
  rw [Finset.length_sort] at hvars
  have hh := Nat.mul_le_mul_right n hcard
  have htable : ∀ xs : List (Fin 64),
      ((xs.map fun i => tableEntry c
        (tablePattern c (i.val / 8)) (tablePattern c (i.val % 8))).flatten).length =
        2 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, tableEntry,
        List.length_cons, List.length_nil] at *
      omega
  unfold localPacket localTable
  rw [List.length_append, List.length_append, List.ofFn_eq_map, htable, List.length_finRange]
  change (bitField c.support.card).length +
    (c.support.sort.flatMap (fun i => bitField i.val)).length + 2 * 64 ≤ _
  have hfield : (bitField c.support.card).length = c.support.card + 1 := by simp [bitField]
  omega

/-- The bit stream sent to the lift compiler. The precision and the positive-square-root
convention are fixed by this packet format. -/
def liftBits {n l : Nat} (F : Formula n (2 ^ l)) : List Bool :=
  bitField n ++ bitField (2 ^ l) ++ bitField (shiftExponent n (2 ^ l)) ++
    bitField (precisionExponent n (2 ^ l)) ++ bitField 0 ++
    (List.ofFn fun i => localPacket (F i)).flatten

/-- The lift input actually written fits a polynomial in its dimensions. -/
theorem liftBits_length {n l : Nat} (F : Formula n (2 ^ l)) :
    (liftBits F).length ≤ (2 ^ l + 1) * (4 * n + 4 * 2 ^ l + 140) := by
  let q := 2 ^ l
  have hflat : ∀ xs : List (Fin q), (xs.flatMap (fun i => localPacket (F i))).length ≤
      xs.length * (3 * n + 132) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hi := localPacket_length (F i)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      exact Nat.add_le_add hi ih |>.trans_eq (Nat.add_comm _ _)
  have hbody := hflat (List.finRange q)
  rw [List.length_finRange] at hbody
  have hf : (List.ofFn fun i => localPacket (F i)).flatten =
      (List.finRange q).flatMap (fun i => localPacket (F i)) := by
    rw [List.ofFn_eq_map]
    rfl
  unfold liftBits
  rw [hf]
  simp only [List.length_append]
  have hfield (k : Nat) : (bitField k).length = k + 1 := by simp [bitField]
  simp only [hfield, shiftExponent, precisionExponent]
  change (n + 1) + (q + 1) + (2 * (n + q + 8) + 1) +
    (n + q + 14 + 1) + (0 + 1) + _ ≤
      (q + 1) * (4 * n + 4 * q + 140)
  have hmul := Nat.mul_le_mul_left q (show 3 * n + 132 ≤ 4 * n + 4 * q + 140 by omega)
  rw [Nat.add_mul, one_mul]
  omega

/-- The encoder chooses the label width and writes the padded local-term packet. -/
def paddedLiftBits {size : Nat} (p : ParsedFormula size) (hm : 0 < p.clauses.length) :
    List Bool := liftBits (padFormula p.formula hm (Nat.clog 2 p.clauses.length))

/-- The concrete compiler input is quadratically bounded in the original bit length. -/
theorem paddedLiftBits_length {size : Nat} (p : ParsedFormula size) (hm : 0 < p.clauses.length) :
    (paddedLiftBits p hm).length ≤ (2 * size + 1) * (12 * size + 140) := by
  have hq := (binary_padding_bounds hm).2.2
  have hn := p.n_le
  have hm' := p.m_le
  refine (liftBits_length _).trans (Nat.mul_le_mul ?_ ?_) <;> omega

end SumQLSSat

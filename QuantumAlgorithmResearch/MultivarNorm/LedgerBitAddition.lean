module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralBounds
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralSemantics
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCeil
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGcdData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
/-! # Fixed-width addition on supplied ledger bit lists

Both the adder and the explicit truncation execute and contribute source work.
Encoding/decoding, caller ledger arithmetic and native Nat.add are not priced.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.LedgerBitAddition

def addTrim (w : ℕ) (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let sum := BinomialStructural.add w xs ys false
  let out := BinomialStructural.take w sum.value
  ⟨out.value,sum.work+out.work,sum.cells+out.cells⟩

theorem addTrim_spec (w : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w)
    (hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys < 2^w) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim w xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
    (addTrim w xs ys).value.length = w ∧
    (addTrim w xs ys).cells ≤ (addTrim w xs ys).work ∧
    (addTrim w xs ys).work ≤ 20*(w+1)^2 := by
  have hv : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (BinomialStructural.add w xs ys false).value =
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys := by
    rw [BinomialStructural.add_value,BinomialErased.add_eq]
    simpa only [Bool.toNat_false,Nat.add_zero] using (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_add w xs ys false hx hy).1
  have ha := BinomialStructural.add_bound w xs ys false
  have ht := BinomialStructural.take_bound w (BinomialStructural.add w xs ys false).value
  refine ⟨?_,?_,?_,?_⟩
  · change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (BinomialStructural.take w _).value = _
    rw [BinomialStructural.take_value]
    exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_take_exact _ w (by rw [hv]; exact hs)).trans hv
  · change (BinomialStructural.take w _).value.length = w
    rw [BinomialStructural.take_value,List.length_take,BinomialStructural.add_length]
    omega
  · change (BinomialStructural.add w xs ys false).cells+
      (BinomialStructural.take w (BinomialStructural.add w xs ys false).value).cells ≤
        (BinomialStructural.add w xs ys false).work+
      (BinomialStructural.take w (BinomialStructural.add w xs ys false).value).work
    exact Nat.add_le_add ha.2.1 ht.1
  · change (BinomialStructural.add w xs ys false).work+
      (BinomialStructural.take w (BinomialStructural.add w xs ys false).value).work ≤ _
    nlinarith [ha.2.2,ht.2]

theorem addTrim_cap (C : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ C.size) (hy : ys.length ≤ C.size)
    (hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ≤ C) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim C.size xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
    (addTrim C.size xs ys).value.length = C.size ∧
    (addTrim C.size xs ys).cells ≤ (addTrim C.size xs ys).work ∧
    (addTrim C.size xs ys).work ≤ 20*(C.size+1)^2 :=
  addTrim_spec C.size xs ys hx hy (hs.trans_lt (Nat.lt_size_self C))

def merge3 (w : ℕ) (xs ys zs : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let ab := addTrim w xs ys
  let abc := addTrim w ab.value zs
  ⟨abc.value,ab.work+abc.work,ab.cells+abc.cells⟩

theorem merge3_spec (w : ℕ) (xs ys zs : List Bool)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) (hz : zs.length ≤ w)
    (hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue zs < 2^w) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (merge3 w xs ys zs).value =
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue zs ∧
    (merge3 w xs ys zs).value.length = w ∧
    (merge3 w xs ys zs).cells ≤ (merge3 w xs ys zs).work ∧
    (merge3 w xs ys zs).work ≤ 40*(w+1)^2 := by
  have hab := addTrim_spec w xs ys hx hy (by omega)
  have habc := addTrim_spec w (addTrim w xs ys).value zs (le_of_eq hab.2.1) hz
    (by rw [hab.1]; exact hs)
  refine ⟨?_,habc.2.1,?_,?_⟩
  · change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim w (addTrim w xs ys).value zs).value = _
    rw [habc.1,hab.1]
  · change (addTrim w xs ys).cells+(addTrim w (addTrim w xs ys).value zs).cells ≤
      (addTrim w xs ys).work+(addTrim w (addTrim w xs ys).value zs).work
    exact Nat.add_le_add hab.2.2.1 habc.2.2.1
  · change (addTrim w xs ys).work+(addTrim w (addTrim w xs ys).value zs).work ≤ _
    nlinarith [hab.2.2.2,habc.2.2.2]

/-- Canonical bits are boundary inputs; their production is not charged here. -/
theorem merge3_nat_cap (C a b c : ℕ) (h : a+b+c ≤ C) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (merge3 C.size a.bits b.bits c.bits).value = a+b+c ∧
    (merge3 C.size a.bits b.bits c.bits).value.length = C.size ∧
    (merge3 C.size a.bits b.bits c.bits).cells ≤
      (merge3 C.size a.bits b.bits c.bits).work ∧
    (merge3 C.size a.bits b.bits c.bits).work ≤ 40*(C.size+1)^2 := by
  have ha : a.bits.length ≤ C.size := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hb : b.bits.length ≤ C.size := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hc : c.bits.length ≤ C.size := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
  have hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a.bits+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue b.bits+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue c.bits <
      2^C.size := by
    rw [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]
    exact h.trans_lt (Nat.lt_size_self C)
  simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits] using merge3_spec C.size a.bits b.bits c.bits ha hb hc hs


def merge4 (w : ℕ) (xs ys zs ts : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let abc := merge3 w xs ys zs
  let out := addTrim w abc.value ts
  ⟨out.value,abc.work+out.work,abc.cells+out.cells⟩

theorem merge4_spec (w : ℕ) (xs ys zs ts : List Bool)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) (hz : zs.length ≤ w)
    (ht : ts.length ≤ w)
    (hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue zs+
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ts < 2^w) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (merge4 w xs ys zs ts).value =
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue zs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ts ∧
    (merge4 w xs ys zs ts).value.length = w ∧
    (merge4 w xs ys zs ts).cells ≤ (merge4 w xs ys zs ts).work ∧
    (merge4 w xs ys zs ts).work ≤ 60*(w+1)^2 := by
  have h3 := merge3_spec w xs ys zs hx hy hz (by omega)
  have h4 := addTrim_spec w (merge3 w xs ys zs).value ts (le_of_eq h3.2.1) ht
    (by rw [h3.1]; exact hs)
  refine ⟨?_,h4.2.1,?_,?_⟩
  · change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim w (merge3 w xs ys zs).value ts).value = _
    rw [h4.1,h3.1]
  · exact Nat.add_le_add h3.2.2.1 h4.2.2.1
  · change (merge3 w xs ys zs).work+(addTrim w (merge3 w xs ys zs).value ts).work ≤ _
    nlinarith [h3.2.2.2,h4.2.2.2]

end QuantumAlgorithmResearch.MultivarNorm.LedgerBitAddition

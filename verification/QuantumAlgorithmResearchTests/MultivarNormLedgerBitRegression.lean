import QuantumAlgorithmResearch.MultivarNorm.LedgerBitAddition
import QuantumAlgorithmResearch.MultivarNorm.CompactTailLedgerBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
namespace Tests.MultivarNormLedgerBit
open QuantumAlgorithmResearch.MultivarNorm
open LedgerBitAddition

example (w : ℕ) (xs ys : List Bool) :
    addTrim w xs ys =
      let sum := BinomialStructural.add w xs ys false
      let out := BinomialStructural.take w sum.value
      ⟨out.value,sum.work+out.work,sum.cells+out.cells⟩ := rfl

example (w : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w)
    (hs : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys < 2^w) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim w xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
    (addTrim w xs ys).value.length = w ∧
    (addTrim w xs ys).cells ≤ (addTrim w xs ys).work ∧
    (addTrim w xs ys).work ≤ 20*(w+1)^2 :=
  addTrim_spec w xs ys hx hy hs

example (w : ℕ) (xs ys zs : List Bool) :
    merge3 w xs ys zs =
      let ab := addTrim w xs ys
      let abc := addTrim w ab.value zs
      ⟨abc.value,ab.work+abc.work,ab.cells+abc.cells⟩ := rfl

example (C a b c : ℕ) (h : CompactTailObserved.Merge3Bound C a b c) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (merge3 C.size a.bits b.bits c.bits).value = a+b+c ∧
    (merge3 C.size a.bits b.bits c.bits).value.length = C.size ∧
    (merge3 C.size a.bits b.bits c.bits).cells ≤
      (merge3 C.size a.bits b.bits c.bits).work ∧
    (merge3 C.size a.bits b.bits c.bits).work ≤ 40*(C.size+1)^2 :=
  merge3_nat_cap C a b c h.2.2.2.2.1

example : (addTrim 0 [] []).value = [] ∧
    (addTrim 0 [] []).work = 3 ∧ (addTrim 0 [] []).cells = 1 := by
  exact ⟨rfl,rfl,rfl⟩

example : (addTrim 3 [false,false,false] [false,false,false]).value = [false,false,false] ∧
    (addTrim 3 [false,false,false] [false,false,false]).work = 58 ∧
    (addTrim 3 [false,false,false] [false,false,false]).cells = 7 := by
  exact ⟨rfl,rfl,rfl⟩

example : (merge3 2 [true] [true] [true]).value = [true,true] ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (merge3 2 [true] [true] [true]).value = 3 ∧
    (merge3 2 [true] [true] [true]).work = 78 ∧
    (merge3 2 [true] [true] [true]).cells = 10 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Truncation is not unconditional natural-number addition. -/
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (addTrim 2 [true,true] [true]).value = 0 ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true,true]+Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true] = 4 := by
  exact ⟨rfl,rfl⟩

/-- Small decoded values do not imply short physical lists. -/
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true,false,false] ≤ 1 ∧
    ¬ ([true,false,false] : List Bool).length ≤ (1 : ℕ).size := by decide

#print axioms addTrim_spec
#print axioms addTrim_cap
#print axioms merge3_spec
#print axioms merge3_nat_cap

end Tests.MultivarNormLedgerBit

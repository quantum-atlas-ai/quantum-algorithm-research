import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralConsumers
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormStructural
open QuantumAlgorithmResearch.MultivarNorm

example : ((BinomialStructural.length [true,false,true]).value,
    (BinomialStructural.length [true,false,true]).work,
    (BinomialStructural.length [true,false,true]).cells) = (3,10,0) := by decide
example : ((BinomialStructural.add 3 [true,true,true] [true] false).value,
    (BinomialStructural.add 3 [true,true,true] [true] false).work,
    (BinomialStructural.add 3 [true,true,true] [true] false).cells) =
      ([false,false,false,true],43,4) := by decide
example : ((BinomialStructural.rootBits []).work,(BinomialStructural.rootBits []).cells) = (6,1) := by decide
example : ((BinomialStructural.gcd [] []).work,(BinomialStructural.gcd [] []).cells) = (5,0) := by decide

-- Zero divisors and arbitrary fuel retain the erased source behavior; no gcd claim on insufficient fuel.
example : (BinomialStructural.divmod [] [true,false,true]).value =
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod [] [true,false,true] := BinomialStructural.divmod_value _ _
example : (BinomialStructural.gcdRun 5 0 [true,false] [true]).value = [true,false] := rfl
example : (BinomialStructural.gcdRun 1 3 [false,true,true] [true,true]).value =
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun 1 3 [false,true,true] [true,true] := BinomialStructural.gcdRun_value _ _ _ _
example : (BinomialStructural.take 2 [true,false,true]).value = [true,false] := by decide
example : (BinomialStructural.gcd [false,false,true,false] [false,true,false]).value =
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcd [false,false,true,false] [false,true,false] := BinomialStructural.gcd_value _ _

-- The same interpreted result supplies arithmetic correctness and its structural certificate.
example (a b : ℕ) :
    let r := BinomialStructural.gcd a.bits b.bits
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value = Nat.gcd a b ∧ r.cells ≤ r.work ∧
      r.work ≤ 1000000*(max a.size b.size+1)^4 := BinomialStructural.gcd_numeric a b
example (n : ℕ) :
    let r := BinomialStructural.rootBits n.bits
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value = Nat.sqrt n ∧ r.cells ≤ r.work ∧
      r.work ≤ 1000000*(n.size+1)^4 := BinomialStructural.root_numeric n
example : (BinomialStructural.rootBits (2^256).bits).work ≤ 1000000*258^4 := by
  generalize hn : (2^256 : ℕ) = n
  have hs : n.size = 257 := by rw [← hn,Nat.size_pow]
  have h := (BinomialStructural.root_numeric n).2.2
  rw [hs] at h
  exact h

-- The tariff depends on stored list length, not merely its decoded integer value.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true] = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true,false,false,false] := by decide
example : (BinomialStructural.rootBits [true]).work <
    (BinomialStructural.rootBits [true,false,false,false]).work := by decide

-- Borrowed input storage is excluded from cumulative fresh cons allocation.
example (xs ys : List Bool) : (BinomialStructural.gcdRun 0 0 xs ys).cells = 0 := rfl

#eval let r := BinomialStructural.gcd (48 : ℕ).bits (18 : ℕ).bits
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value,r.work,r.cells)
#eval let r := BinomialStructural.rootBits (10 : ℕ).bits
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value,r.work,r.cells)
#eval let r := BinomialStructural.rootBits (65535 : ℕ).bits
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value,r.work,r.cells)
#eval let r := BinomialStructural.divmod [true,true] [true,true,true]
      (r.value,r.work,r.cells)

end Tests.MultivarNormStructural

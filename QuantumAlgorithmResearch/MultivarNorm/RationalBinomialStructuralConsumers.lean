module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralLoops
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasure
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
/-! # Numeric consumers of the source interpretation

Encoding and decoding are visible boundaries, not included in these tariffs.
No conclusion below is a host-time or peak-memory claim for the complete target.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- The same interpreted gcd result carries correctness, source work and cumulative cells. -/
theorem gcd_numeric (a b : ℕ) :
    let r := gcd a.bits b.bits
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value = Nat.gcd a b ∧ r.cells ≤ r.work ∧
      r.work ≤ 1000000*(max a.size b.size+1)^4 := by
  refine ⟨?_,?_⟩
  · rw [gcd_value,BinomialErased.gcd_eq]
    simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits] using (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_gcd a.bits b.bits).1
  · apply gcd_bound (max a.size b.size)
    · rw [Nat.size_eq_bits_len]; exact le_max_left _ _
    · rw [Nat.size_eq_bits_len]; exact le_max_right _ _

/-- The same interpreted root yields the exact integer sqrt with a source-model budget. -/
theorem root_numeric (n : ℕ) :
    let r := rootBits n.bits
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value = Nat.sqrt n ∧ r.cells ≤ r.work ∧
      r.work ≤ 1000000*(n.size+1)^4 := by
  refine ⟨?_,?_⟩
  · rw [rootBits_decode,BinomialErased.root_eq]
    exact (congrArg Prod.fst (binomial_register_sqrt n).1).trans (binomial_binary_sqrt n).1
  · simpa only [Nat.size_eq_bits_len] using rootBits_bound n.bits

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

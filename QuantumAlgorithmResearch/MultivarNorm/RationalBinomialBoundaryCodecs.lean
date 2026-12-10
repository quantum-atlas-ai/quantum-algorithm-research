module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralBounds
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Exact binary conversion and its width-sensitive source cost -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- The binary recursion has exactly one fresh Bool cell per significant input bit. -/
theorem encode_spec (n : ℕ) : (encode n).value = n.bits ∧ (encode n).cells = n.size ∧
    (encode n).cells ≤ (encode n).work ∧ (encode n).work ≤ 10*(n.size+1)^2 := by
  induction n using Nat.binaryRec' with
  | zero => rw [encode,dif_pos rfl]; norm_num
  | bit b n h ih =>
    have hn : Nat.bit b n ≠ 0 := by
      intro hz
      have hb := Nat.bits_append_bit n b h
      rw [hz,Nat.zero_bits] at hb
      cases hb
    rw [encode,dif_neg hn,Nat.div2_bit,Nat.bodd_bit,Nat.size_bit hn,Nat.bits_append_bit n b h]
    dsimp only
    refine ⟨congrArg (List.cons b) ih.1,by omega,by omega,?_⟩
    nlinarith [ih.2.2.2]

/-- High zero bits need not be removed: numerical width is bounded by stored length. -/
theorem bitValue_width (xs : List Bool) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs).size ≤ xs.length := by
  apply Nat.size_le.mpr
  induction xs with
  | nil => norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]
  | cons b bs ih =>
    cases b <;> simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,List.length_cons,pow_succ] <;> simp at * <;> omega

/-- Decode charges each actual shifted operand; redundant high zero bits still require visits. -/
theorem decode_spec (xs : List Bool) : (decode xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs ∧
    (decode xs).cells = 0 ∧ (decode xs).work ≤ 10*(xs.length+1)^2 := by
  induction xs with
  | nil => norm_num [decode,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]
  | cons b bs ih =>
    have hv : (decode bs).value.size ≤ bs.length := by rw [ih.1]; exact bitValue_width bs
    have hshift : (2*(decode bs).value).size ≤ bs.length+1 := by
      apply Nat.size_le.mpr
      have h := Nat.size_le.mp hv
      rw [pow_succ]
      omega
    simp only [decode,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,List.length_cons]
    refine ⟨by rw [ih.1],ih.2.1,?_⟩
    nlinarith [ih.2.2]

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

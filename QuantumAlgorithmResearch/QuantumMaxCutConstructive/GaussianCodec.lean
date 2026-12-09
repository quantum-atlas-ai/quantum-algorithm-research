import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The canonical eight-natural codec for an original redundant Gaussian pair.
The real fraction is followed by the imaginary fraction; neither is reduced.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec

def encode (z : RedundantCayley.Gaussian) : Bits :=
  RedundantGridTable.encode z.1 ++ RedundantGridTable.encode z.2

theorem encode_length {b : ℕ} {z : RedundantCayley.Gaussian}
    (h : RedundantCayley.PairBound b z) : (encode z).length ≤ 16 * b + 24 := by
  have hx := RedundantGridTable.encode_length h.1
  have hy := RedundantGridTable.encode_length h.2
  simp only [encode, List.length_append]
  omega

/-- Every stored field is bounded by the length of the actual input word.
This concerns the eight unreduced natural fields, not their rational values. -/
theorem encode_bound (z : RedundantCayley.Gaussian) :
    RedundantCayley.PairBound (encode z).length z := by
  have field {n L : ℕ} (h : n.bits.length ≤ L) : n ≤ 2 ^ L := by
    have hs : n.size ≤ L := by simpa only [Nat.size_eq_bits_len] using h
    exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) hs)
  have lengths : (encode z).length =
      2 * (z.1.num.1.bits.length + z.1.num.2.bits.length +
        z.1.den.1.bits.length + z.1.den.2.bits.length +
        z.2.num.1.bits.length + z.2.num.2.bits.length +
        z.2.den.1.bits.length + z.2.den.2.bits.length) + 8 := by
    simp only [encode, RedundantGridTable.encode, natBits, List.length_append,
      List.length_replicate, List.length_singleton]
    omega
  exact ⟨⟨⟨field (by omega), field (by omega)⟩,
    ⟨field (by omega), field (by omega)⟩⟩,
    ⟨⟨field (by omega), field (by omega)⟩,
    ⟨field (by omega), field (by omega)⟩⟩⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec

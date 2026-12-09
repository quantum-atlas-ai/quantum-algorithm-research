import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicReverseRows
set_option backward.isDefEq.respectTransparency false
/-! # Actual little-endian packing of old row and higher output prefix -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false

/-- The exact `a | (prefix << s)` pattern passed to Python on_pattern. -/
def rowPrefixPattern (a pref s : ℕ) : ℕ := a ||| (pref <<< s)

theorem rowPrefixPattern_low (a pref s i : ℕ) (hi : i < s) :
    (rowPrefixPattern a pref s).testBit i = a.testBit i := by
  simp [rowPrefixPattern, Nat.testBit_shiftLeft, show ¬i ≥ s by omega]

theorem rowPrefixPattern_high (a pref s j : ℕ) (ha : a < 2^s) :
    (rowPrefixPattern a pref s).testBit (s+j) = pref.testBit j := by
  have hz : a.testBit (s+j) = false := Nat.testBit_lt_two_pow
    (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [rowPrefixPattern, hz, Nat.testBit_shiftLeft]

/-- The position in the concatenated control list is s+j, while physical
output wire is s+bit+1+j. This offset is why the high list is not reversed. -/
theorem rowPrefixPattern_control_bits (a pref s bit j : ℕ) (ha : a < 2^s) :
    (rowPrefixPattern a pref s).testBit (s+j) = (pref * 2^(bit+1)).testBit (bit+1+j) := by
  rw [rowPrefixPattern_high a pref s j ha]
  have h : pref * 2^(bit+1) = pref <<< (bit+1) := (Nat.shiftLeft_eq _ _).symm
  rw [h, Nat.testBit_shiftLeft]
  simp

/-- The ideal frontier basis word has all not-yet-prepared low output bits
zero. This definition describes input data, not a state-preparation oracle. -/
def prefixRegister (a pref s bit : ℕ) : ℕ := rowPrefixPattern a (pref <<< (bit+1)) s

theorem prefixRegister_old_bits (a pref s bit i : ℕ) (hi : i < s) :
    (prefixRegister a pref s bit).testBit i = (rowPrefixPattern a pref s).testBit i := by
  simp only [prefixRegister, rowPrefixPattern_low a _ s i hi]

theorem prefixRegister_target_zero (a pref s bit : ℕ) (ha : a < 2^s) :
    (prefixRegister a pref s bit).testBit (s+bit) = false := by
  rw [prefixRegister, rowPrefixPattern_high a _ s bit ha, Nat.testBit_shiftLeft]
  simp

theorem prefixRegister_high_bits (a pref s bit j : ℕ) (ha : a < 2^s) :
    (prefixRegister a pref s bit).testBit (s+bit+1+j) =
      (rowPrefixPattern a pref s).testBit (s+j) := by
  have hi : s+bit+1+j = s+(bit+1+j) := by omega
  rw [prefixRegister, hi, rowPrefixPattern_high a _ s (bit+1+j) ha,
    rowPrefixPattern_high a pref s j ha, Nat.testBit_shiftLeft]
  simp

theorem rational_source_old_bound {n : ℕ} (a : Fin n) :
    a.val < 2^rowAddressBits n := a.isLt.trans_le (rowAddressBits_capacity n)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

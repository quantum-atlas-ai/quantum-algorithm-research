module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketSize
/-! # Canonical rational inputs and integer packet storage -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Clearing two rational denominators is an exact finite operation. -/
theorem binomial_rational_common (c : ℚ × ℚ) :
    binomialCommonInput (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) = c := by
  have h1 : (c.1.den : ℚ) ≠ 0 := by exact_mod_cast c.1.den_ne_zero
  have h2 : (c.2.den : ℚ) ≠ 0 := by exact_mod_cast c.2.den_ne_zero
  apply Prod.ext
  · simp only [binomialCommonInput, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_div_mul_right _ _ h2]
    exact c.1.num_div_den
  · simp only [binomialCommonInput, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_comm (c.1.den : ℚ) (c.2.den : ℚ), mul_div_mul_right _ _ h1]
    exact c.2.num_div_den

/-- The canonical packet decodes to the same previously certified scalar. -/
theorem binomial_rational_packet_decode (c : ℚ × ℚ) (N : ℕ) (hN : 0 < N) :
    (binomialRationalPacket c N).decode = binomialScalarSphere c N := by
  unfold binomialRationalPacket
  rw [binomial_packet_decode _ _ _ _ (Nat.mul_pos c.1.den_pos c.2.den_pos) hN,
    binomial_rational_common]

/-- A unit-disk rational pair satisfies the integer input test, without rounding. -/
theorem binomial_rational_integer_disk (c : ℚ × ℚ)
    (hc : rationalBinomialComplexSquare c ≤ 1) :
    (c.1.num*(c.2.den : ℤ))^2+(c.2.num*(c.1.den : ℤ))^2 ≤
      ((c.1.den*c.2.den : ℕ) : ℤ)^2 := by
  let D := c.1.den*c.2.den
  have hD : (0 : ℚ) < D := by exact_mod_cast Nat.mul_pos c.1.den_pos c.2.den_pos
  rw [← binomial_rational_common c] at hc
  simp only [binomialCommonInput,rationalBinomialComplexSquare,div_pow,← add_div] at hc
  have h := (div_le_one (sq_pos_of_pos hD)).1 hc
  exact_mod_cast h

/-- Storage grows with binary denominator length and log N, not with N itself. -/
theorem binomial_rational_packet_bits (c : ℚ × ℚ) (N : ℕ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    (binomialRationalPacket c N).bits ≤
      4*(3+2*(N.size+(c.1.den*c.2.den).size))+3 := by
  exact (binomial_packet_storage _ _ _ _ (Nat.mul_pos c.1.den_pos c.2.den_pos) hN
    (binomial_rational_integer_disk c hc)).2.2.2.2.2

end QuantumAlgorithmResearch.MultivarNorm

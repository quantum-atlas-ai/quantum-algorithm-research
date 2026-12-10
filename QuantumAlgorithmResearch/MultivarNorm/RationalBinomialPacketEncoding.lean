module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarGeometry
public import Mathlib.Tactic.FieldSimp
/-! # Exact decoding of saved integer scalar data -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The unreduced denominator stays positive without a spectral gap premise. -/
theorem binomial_packet_den_pos (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) :
    0 < (binomialIntegerPacket A B D N).den := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hk : (0 : ℤ) ≤ binomialPacketRoot A B D N := by positivity
  dsimp only [binomialIntegerPacket]
  have hv : 0 < ((N : ℤ)+binomialPacketRoot A B D N)*D := by positivity
  have hw : 0 ≤ (A^2+B^2)*(N : ℤ)^2 := by positivity
  nlinarith [sq_pos_of_pos hv]

/-- G82: no additional approximation occurs when serializing the scalar result. -/
theorem binomial_packet_decode (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) :
    (binomialIntegerPacket A B D N).decode = binomialScalarSphere (binomialCommonInput A B D) N := by
  let k := binomialPacketRoot A B D N
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hs : binomialScalarLower (binomialCommonInput A B D) N = (k : ℚ)/N := rfl
  have hL : (0 : ℚ) < (1+(k : ℚ)/N)^2+((A : ℚ)/D)^2+((B : ℚ)/D)^2 := by positivity
  have hden : (0 : ℚ) < (((N : ℚ)+k)*D)^2+((A : ℚ)^2+B^2)*(N : ℚ)^2 := by
    have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    have hNpos : (0 : ℚ) < N := by exact_mod_cast hN
    positivity
  simp only [binomialScalarSphere, binomialScalarDenom]
  rw [hs]
  simp only [binomialCommonInput, rationalBinomialComplexSquare]
  simp only [BinomialScalarPacket.decode, binomialIntegerPacket]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    dsimp only
    push_cast
    field_simp
    ring

end QuantumAlgorithmResearch.MultivarNorm

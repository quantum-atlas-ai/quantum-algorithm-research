module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketEncoding
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSqrt
/-! # Polynomial magnitude and logarithmic storage of actual output integers -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The common-denominator test is exactly the existing unit-disk premise. -/
theorem binomial_common_disk (A B : ℤ) (D : ℕ) (hD : 0 < D)
    (hc : A^2+B^2 ≤ (D : ℤ)^2) :
    rationalBinomialComplexSquare (binomialCommonInput A B D) ≤ 1 := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hcq : (A : ℚ)^2+(B : ℚ)^2 ≤ (D : ℚ)^2 := by exact_mod_cast hc
  simp only [binomialCommonInput,rationalBinomialComplexSquare,div_pow,← add_div]
  exact (div_le_one (sq_pos_of_pos hDq)).2 hcq

private theorem root_le (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hc : A^2+B^2 ≤ (D : ℤ)^2) : binomialPacketRoot A B D N ≤ N := by
  have hdisk := binomial_common_disk A B D hD hc
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  have hsquare : 0 ≤ rationalBinomialComplexSquare (binomialCommonInput A B D) := by
    unfold rationalBinomialComplexSquare; positivity
  obtain ⟨hs,hs2,_⟩ := rational_binomial_sqrt_down
    (1-rationalBinomialComplexSquare (binomialCommonInput A B D)) N
    (sub_nonneg.mpr hdisk) (by linarith) hN
  have hle : rationalBinomialSqrtDown (1-rationalBinomialComplexSquare
      (binomialCommonInput A B D)) N ≤ 1 := by nlinarith
  change (binomialPacketRoot A B D N : ℚ)/N ≤ 1 at hle
  exact_mod_cast (div_le_one hn).1 hle

private theorem integer_sphere (A B : ℤ) (D N : ℕ) :
    let p := binomialIntegerPacket A B D N
    p.x^2+p.y^2+p.r^2=p.den^2 := by
  dsimp only [binomialIntegerPacket]
  ring

/-- The actual unreduced output integers have a quadratic bound in N times input denominator. -/
theorem binomial_packet_magnitudes (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hc : A^2+B^2 ≤ (D : ℤ)^2) :
    let p := binomialIntegerPacket A B D N
    0 < p.den ∧ p.den ≤ 5*((N : ℤ)*D)^2 ∧
    |p.x| ≤ p.den ∧ |p.y| ≤ p.den ∧ |p.r| ≤ p.den := by
  let p := binomialIntegerPacket A B D N
  have hp : 0 < p.den := binomial_packet_den_pos A B D N hD hN
  have hroot : (binomialPacketRoot A B D N : ℤ) ≤ N := by
    exact_mod_cast root_le A B D N hD hN hc
  have hroot0 : (0 : ℤ) ≤ binomialPacketRoot A B D N := by positivity
  have hv : (((N : ℤ)+binomialPacketRoot A B D N)*D)^2 ≤ (2*(N : ℤ)*D)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hw := mul_le_mul_of_nonneg_right hc (sq_nonneg (N : ℤ))
  have hd : p.den ≤ 5*((N : ℤ)*D)^2 := by
    dsimp only [p,binomialIntegerPacket]
    nlinarith only [hv,hw]
  have hh := integer_sphere A B D N
  change p.x^2+p.y^2+p.r^2=p.den^2 at hh
  refine ⟨hp,hd,?_,?_,?_⟩ <;> apply (sq_le_sq₀ (abs_nonneg _) hp.le).1 <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.r]

end QuantumAlgorithmResearch.MultivarNorm

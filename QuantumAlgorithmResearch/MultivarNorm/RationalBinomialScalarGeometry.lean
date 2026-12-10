module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSqrt
/-! # Rational normalization identities for the emitted scalar gate -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The denominator is never singular, even at the unit-circle boundary. -/
theorem binomial_scalar_enclosure (c : ℚ × ℚ) (N : ℕ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    0 ≤ binomialScalarLower c N ∧ 1 ≤ binomialScalarDenom c N ∧
    0 ≤ binomialScalarErrorSquare c N ∧ binomialScalarErrorSquare c N ≤ 1 ∧
    binomialScalarErrorSquare c N < 3/(N : ℚ) := by
  have hq : 0 ≤ rationalBinomialComplexSquare c := by
    unfold rationalBinomialComplexSquare
    positivity
  obtain ⟨hs,hsq,he⟩ := rational_binomial_sqrt_down (1-rationalBinomialComplexSquare c) N
    (by linarith) (by linarith) hN
  change 0 ≤ binomialScalarLower c N at hs
  change binomialScalarLower c N^2 ≤ 1-rationalBinomialComplexSquare c at hsq
  refine ⟨hs,?_,?_,?_,he⟩
  · unfold binomialScalarDenom
    nlinarith
  · unfold binomialScalarErrorSquare
    linarith
  · unfold binomialScalarErrorSquare
    nlinarith [sq_nonneg (binomialScalarLower c N)]

/-- All coordinates are rational and their norm is exactly one. -/
theorem binomial_scalar_sphere (c : ℚ × ℚ) (N : ℕ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    let v := binomialScalarSphere c N
    v.1^2+v.2.1^2+v.2.2^2 = 1 := by
  have hL : binomialScalarDenom c N ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (binomial_scalar_enclosure c N hc hN).2.1)
  dsimp only [binomialScalarSphere]
  field_simp [hL]
  unfold binomialScalarDenom rationalBinomialComplexSquare
  ring

/-- The correction distance is exact, not estimated by floating arithmetic. -/
theorem binomial_scalar_correction (c : ℚ × ℚ) (N : ℕ)
    (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    let v := binomialScalarSphere c N
    (v.1-c.1)^2+(v.2.1-c.2)^2+(v.2.2-binomialScalarLower c N)^2 =
      binomialScalarErrorSquare c N^2/binomialScalarDenom c N := by
  have hL : binomialScalarDenom c N ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (binomial_scalar_enclosure c N hc hN).2.1)
  dsimp only [binomialScalarSphere]
  field_simp [hL]
  unfold binomialScalarDenom binomialScalarErrorSquare rationalBinomialComplexSquare
  ring

end QuantumAlgorithmResearch.MultivarNorm

module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramPacket
/-! # Binary payload of the complete numerical program, separate from execution time -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

def binomialScalarInputDen (c : ℚ × ℚ) : ℕ := c.1.den*c.2.den

private theorem square_le (c : ℚ × ℚ) (hc : ‖rationalBinomialComplex c‖ ≤ 1) :
    rationalBinomialComplexSquare c ≤ 1 := by
  have hs : ‖rationalBinomialComplex c‖^2 ≤ 1 := by
    nlinarith [norm_nonneg (rationalBinomialComplex c)]
  rw [rational_binomial_complex_norm_sq] at hs
  exact_mod_cast hs

/-- Three integer packets, one binary grid and two flags have an explicit total payload bound. -/
theorem binomial_program_packet_bits (t : ℚ) (d u : ℚ × ℚ) (η : ℚ)
    (hu : ‖rationalBinomialComplex u‖ ≤ 1)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    (binomialProgramPacket t d u η).bits ≤
      47+25*(binomialScalarPrecisionGrid η).size+
        8*((binomialScalarInputDen u).size+
          (binomialScalarInputDen (binomialRationalCoupling t d)).size+t.den.size) := by
  let N := binomialScalarPrecisionGrid η
  have hN : 0 < N := by unfold N binomialScalarPrecisionGrid; omega
  have ht : t^2 ≤ 1 := by
    have htr : (t : ℝ)^2 ≤ 1 := by nlinarith [norm_nonneg (rationalBinomialComplex d)]
    exact_mod_cast htr
  have ha : ‖rationalBinomialComplex (binomialRationalCoupling t d)‖ ≤ 1 := by
    rw [binomial_rational_coupling_eq]
    exact (binomial_coupling t (rationalBinomialComplex d) hd).1
  have hU := binomial_rational_packet_bits u N (square_le u hu) hN
  have hA := binomial_rational_packet_bits (binomialRationalCoupling t d) N
    (square_le _ ha) hN
  have hT := binomial_rational_packet_bits (t,0) N
    (by simpa [rationalBinomialComplexSquare] using ht) hN
  simp only [Rat.den_zero,mul_one] at hT
  dsimp only [BinomialProgramPacket.bits,binomialProgramPacket,binomialScalarInputDen]
  change N.size+(binomialRationalPacket u N).bits+
    (binomialRationalPacket (binomialRationalCoupling t d) N).bits+
    (binomialRationalPacket (t,0) N).bits+2 ≤ _
  dsimp only [N] at hU hA hT ⊢
  omega

/-- The saved normalization is still the certified near-optimal one. -/
theorem binomial_target_packet_scale (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let p := binomialTargetPacket d z τ η
    0 < p.beta ∧ quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z) ≤
      (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*
        quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z) := by
  exact rational_binomial_complex_scale_bounds d z τ hτ hc

end QuantumAlgorithmResearch.MultivarNorm

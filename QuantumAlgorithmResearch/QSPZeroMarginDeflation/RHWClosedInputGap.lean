import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedInputScaling
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G643: the original closed bound supplies both the chosen strict gap and
an explicit error against the original, unscaled response. -/
theorem rhw_closed_input_gap_certificate : ∀ (d b v : ℕ) (w : Vector ℤ (d+1)),
  (∀ x : ℝ,0 ≤ x → x ≤ 1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1) →
  ∀ x : ℝ,0 ≤ x → x ≤ 1 →
    |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x| ≤ 1-1/(2:ℝ)^v ∧
    |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x-
      rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1/(2:ℝ)^v := by
  intro d b v w h x hx hx1
  have hc := rhw_closed_input_function_certificate d b v w
  have he := hc.2.2.2 x
  constructor
  · rw [he,abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_mul_of_nonneg_left (h x hx hx1) hc.1).trans_eq (by rw [mul_one]; rfl)
  · rw [he]
    let f := rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x
    change |rhwClosedScaleValue v*f-f| ≤ _
    rw [show rhwClosedScaleValue v*f-f= -(1/(2:ℝ)^v)*f by dsimp [rhwClosedScaleValue]; ring,
      abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<1/(2:ℝ)^v)]
    exact (mul_le_mul_of_nonneg_left (h x hx hx1) (by positivity)).trans_eq (by ring)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

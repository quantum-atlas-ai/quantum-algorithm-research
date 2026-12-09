import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeBounds
set_option backward.isDefEq.respectTransparency false
/-! Original input certificates for the same full exp and both old ledgers. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G410: no additional parameter or counter width premise. -/
theorem gaussian_exp_lifetime_work_certificate : ∀ (a B b W : ℕ) (x : GaussianDyadicScalar), GaussianExpWorkBounded a x B b W →
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let r := gaussianIntegerExpLive a x B b
  r.previous.previous.charge + r.previous.extraCharge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 ∧
  r.peak ≤ 128 * (n + h + 2) * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  intro a B b W x hw
  refine ⟨?_, gaussian_exp_lifetime_peak a B b W x hw⟩
  rw [gaussian_exp_lifetime_previous, gaussian_extended_integer_exp_total]
  exact gaussian_scan_integer_exp_charge a B b W x hw

/-- G411: accuracy, complete scan charge, and live residency use one output. -/
theorem gaussian_exp_lifetime_certificate : ∀ (a B b : ℕ) (x : GaussianDyadicScalar), ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let W := gaussianIntegerExpBits a x B b
  let r := gaussianIntegerExpLive a x B b
  ‖gaussianScalarDecode b r.previous.previous.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
  r.previous.previous.charge + r.previous.extraCharge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 ∧
  r.peak ≤ 128 * (n + h + 2) * (W + 32) + 1048576 * (W + 32) ^ 2 := by
  intro a B b x hx
  have h := gaussian_exp_lifetime_work_certificate a B b (gaussianIntegerExpBits a x B b) x
    (gaussian_integer_exp_work_bits a x B b)
  refine ⟨?_, h.1, h.2⟩
  rw [gaussian_exp_lifetime_previous, gaussian_extended_integer_exp_previous, gaussian_loop_scan_integer_exp_value]
  exact gaussian_integer_dyadic_exp_error a B b x hx

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

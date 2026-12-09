import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationInput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationDecode
set_option backward.isDefEq.respectTransparency false
/-! Full frozen representation contract, not just the scale or input helper. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_cayley_rotation_representation_certificate :
    (∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      0 < p.denominator → 0 < r.etaDen →
      (boundaryCayleyRotateInput p r).denominator = p.denominator*r.etaDen^2 ∧
      0 < (boundaryCayleyRotateInput p r).denominator ∧
      boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r) =
        (boundaryCayleyInputPolynomial p).comp (C (boundaryCayleyContactPoint r)*X)) ∧
    (∀ (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2) (s : ℕ),
      0 < r.etaDen →
      let k := boundaryCayleyRotationShift r s
      let h := boundaryCayleyRotationQuotient r s
      let γ := boundaryCayleyRotationGamma r s
      0 < h ∧ r.etaDen^2*h ≤ 2^k ∧ 2^k-r.etaDen^2*h < r.etaDen^2 ∧
      0 < γ ∧ γ ≤ 1 ∧ 0 ≤ 1-γ ∧ 1-γ < 1/(2:ℝ)^(s+4) ∧
      (boundaryCayleyClearRotate r a s).precision = a.precision+k ∧
      boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s) =
        C (γ : ℂ) * boundaryCayleyRotationPullback r (boundaryCayleyArrayPolynomial a)) :=
  ⟨boundary_cayley_rotation_input_certificate,boundary_cayley_rotation_output_certificate⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationScale
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false

/-! Exact decoding of the integer quadratic clear-and-rotate matrix. These
identities hold for every Gaussian dyadic array, without a unit-contact premise. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Arbitrary shifts and shared quotients already implement exact scalar pullback. -/
theorem boundary_cayley_clear_rotate_at_polynomial
    (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2)
    (shift quotient : ℕ) (hE : 0 < r.etaDen) :
    boundaryCayleyArrayPolynomial (boundaryCayleyClearRotateAt r a shift quotient) =
      C (((((r.etaDen^2*quotient:ℕ):ℝ)/(2:ℝ)^shift):ℝ):ℂ) *
        boundaryCayleyRotationPullback r (boundaryCayleyArrayPolynomial a) := by
  have hER : (r.etaDen:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hE
  have hb : (2:ℝ)^a.precision ≠ 0 := by positivity
  have hk : (2:ℝ)^shift ≠ 0 := by positivity
  let g : ℝ := ((r.etaDen^2*quotient:ℕ):ℝ)/(2:ℝ)^shift
  change boundaryCayleyArrayPolynomial (boundaryCayleyClearRotateAt r a shift quotient) =
    C (g:ℂ) * boundaryCayleyRotationPullback r (boundaryCayleyArrayPolynomial a)
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyRotationPullback, boundaryCayleyArrayPolynomial,
    generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ,
    boundaryCayleyClearRotateAt, boundaryCayleyContactPoint]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, pow_two, pow_add] <;>
    dsimp only [g] <;> push_cast <;> field_simp <;> ring

/-- The entire output half of the representation contract, including the exact
literal output precision and all seven bounds on the fixed shared scale. -/
theorem boundary_cayley_rotation_output_certificate :
    ∀ (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2) (s : ℕ),
    0 < r.etaDen →
    let k := boundaryCayleyRotationShift r s
    let h := boundaryCayleyRotationQuotient r s
    let γ := boundaryCayleyRotationGamma r s
    0 < h ∧ r.etaDen^2*h ≤ 2^k ∧ 2^k-r.etaDen^2*h < r.etaDen^2 ∧
    0 < γ ∧ γ ≤ 1 ∧ 0 ≤ 1-γ ∧ 1-γ < 1/(2:ℝ)^(s+4) ∧
    (boundaryCayleyClearRotate r a s).precision = a.precision+k ∧
    boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s) =
      C (γ : ℂ) * boundaryCayleyRotationPullback r (boundaryCayleyArrayPolynomial a) := by
  intro r a s hE
  obtain ⟨hh, hmul, hrem, hpos, hone, hnonneg, hsmall⟩ :=
    boundary_cayley_rotation_scale_bounds r s hE
  exact ⟨hh, hmul, hrem, hpos, hone, hnonneg, hsmall, rfl,
    boundary_cayley_clear_rotate_at_polynomial r a
      (boundaryCayleyRotationShift r s) (boundaryCayleyRotationQuotient r s) hE⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicModel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Exact representation of the dyadic adapter, and a concrete obstruction to
bounding the expanded denominator without a unit-contact promise. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem boundary_cayley_from_dyadic_polynomial (a : GaussianDyadicArray 2) :
    boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic a) =
      boundaryCayleyArrayPolynomial a := by
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyInputPolynomial, boundaryCayleyFromDyadic,
    boundaryCayleyArrayPolynomial, generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ,
    Complex.mk_eq_add_mul_I, div_eq_mul_inv]
  ring

theorem boundary_cayley_from_dyadic_denominator_size (a : GaussianDyadicArray 2) :
    (boundaryCayleyFromDyadic a).denominator.size = a.precision + 1 := by
  exact Nat.size_pow

theorem boundary_cayley_dyadic_payload_eq (a : GaussianDyadicArray 2) :
    gaussianArrayPayload a = a.precision.size + boundaryCayleyDyadicNumeratorBits a + 6 := by
  simp [gaussianArrayPayload, boundaryCayleyDyadicNumeratorBits,
    boundaryCayleyDyadicMagnitudes, Fin.sum_univ_succ]
  ring

theorem boundary_cayley_explicit_payload_eq (a : GaussianDyadicArray 2) :
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) =
      (boundaryCayleyFromDyadic a).denominator.size + boundaryCayleyDyadicNumeratorBits a + 6 := by
  simp [boundaryCayleyExplicitInputBits, boundaryCayleyFromDyadic,
    boundaryCayleyDyadicNumeratorBits, boundaryCayleyDyadicMagnitudes]
  ring

/-- All six exact representation identities, with no contact assumption. -/
theorem boundary_cayley_dyadic_representation_certificate : ∀ a : GaussianDyadicArray 2,
    (boundaryCayleyFromDyadic a).denominator = 2^a.precision ∧
    0 < (boundaryCayleyFromDyadic a).denominator ∧
    boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic a) = boundaryCayleyArrayPolynomial a ∧
    (boundaryCayleyFromDyadic a).denominator.size = a.precision + 1 ∧
    gaussianArrayPayload a = a.precision.size + boundaryCayleyDyadicNumeratorBits a + 6 ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) =
      (boundaryCayleyFromDyadic a).denominator.size + boundaryCayleyDyadicNumeratorBits a + 6 := by
  intro a
  refine ⟨rfl, ?_, boundary_cayley_from_dyadic_polynomial a,
    boundary_cayley_from_dyadic_denominator_size a,
    boundary_cayley_dyadic_payload_eq a, boundary_cayley_explicit_payload_eq a⟩
  change 0 < 2^a.precision
  positivity

/-- A bounded constant polynomial with compact exponent encoding has no unit
contact and has a denominator word longer than its entire input payload. -/
theorem boundary_cayley_dyadic_no_contact_counterexample :
    let a : GaussianDyadicArray 2 := ⟨16,#v[(1,0),(0,0),(0,0)]⟩
    gaussianArrayPayload a = 12 ∧
    (boundaryCayleyFromDyadic a).denominator.size = 17 ∧
    (∀ z : ℂ, ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1/(65536:ℝ)) ∧
    ¬ (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1) := by
  dsimp only
  have hnorm (z : ℂ) :
      ‖(boundaryCayleyArrayPolynomial ⟨16,#v[(1,0),(0,0),(0,0)]⟩).eval z‖ =
        1/(65536:ℝ) := by
    rw [← boundary_cayley_from_dyadic_polynomial]
    norm_num [boundaryCayleyInputPolynomial, boundaryCayleyFromDyadic, norm_inv]
  refine ⟨by decide, by decide, hnorm, ?_⟩
  rintro ⟨z, _, hz⟩
  rw [hnorm] at hz
  norm_num at hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

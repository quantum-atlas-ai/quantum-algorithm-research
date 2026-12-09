module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatEuclid
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Ring

/-!
# Exact rational source interpretation

The actual untrimmed source lists decode to the integer defect quartic mapped
into `ℚ` and its formal derivative. These identities hold for every input,
including denominator zero and vanishing leading coefficients. Full G6 also
closes actual Euclid execution totality; contact-locator completeness and fees
are not asserted.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

/-- The raw source always stores five coefficients; no trimming is implicit. -/
theorem boundary_cayley_rat_source_length (p : BoundaryCayleyInput) :
    (boundaryCayleyRatSource p).length = 5 := by
  rfl

/-- The raw derivative source always stores four coefficients, even when zero. -/
theorem boundary_cayley_rat_derivative_source_length (p : BoundaryCayleyInput) :
    (boundaryCayleyRatDerivativeSource p).length = 4 := by
  rfl

/-- The actual rational source decodes to the original integer defect quartic. -/
theorem boundary_cayley_rat_source_polynomial (p : BoundaryCayleyInput) :
    boundaryCayleyRatSourcePolynomial p =
      (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).map
        (Int.castRingHom ℚ) := by
  simp only [boundaryCayleyRatSourcePolynomial, boundaryCayleyRatSource,
    boundaryCayleyRatPolynomial, boundaryCayleyQuarticPolynomial,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom]
  ring

/-- The actual rational derivative source decodes to the formal derivative. -/
theorem boundary_cayley_rat_derivative_source (p : BoundaryCayleyInput) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p) =
      (boundaryCayleyRatSourcePolynomial p).derivative := by
  simp only [boundaryCayleyRatDerivativeSource, boundaryCayleyRatSourcePolynomial,
    boundaryCayleyRatSource, boundaryCayleyRatPolynomial,
    Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero]
  simp only [map_mul, map_ofNat]
  ring

/-- Evaluation of the rational source in `ℝ` is evaluation of the original
integer quartic, without any condition on the input or evaluation point. -/
theorem boundary_cayley_rat_source_eval₂_real (p : BoundaryCayleyInput) (t : ℝ) :
    (boundaryCayleyRatSourcePolynomial p).eval₂ (Rat.castHom ℝ) t =
      (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
        (Int.castRingHom ℝ) t := by
  rw [boundary_cayley_rat_source_polynomial, Polynomial.eval₂_map,
    RingHom.ext_int ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]

/-- Full G6: exact original quartic and derivative identities together with
the actual finite Euclid run for EVERY original input, including zero source. -/
theorem boundary_cayley_rat_source_certificate : ∀ p : BoundaryCayleyInput,
    boundaryCayleyRatSourcePolynomial p =
      (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).map (Int.castRingHom ℚ) ∧
    boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p) =
      (boundaryCayleyRatSourcePolynomial p).derivative ∧
    (∃ g : BoundaryCayleyRatWords,
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some g) := by
  intro p
  have hT : (boundaryCayleyRatTrim (boundaryCayleyRatSource p)).length ≤ 5 := by
    calc
      _ ≤ (boundaryCayleyRatSource p).length := boundary_cayley_rat_trim_length_le _
      _ = 5 := boundary_cayley_rat_source_length p
  have hD : (boundaryCayleyRatTrim (boundaryCayleyRatDerivativeSource p)).length ≤ 5 := by
    calc
      _ ≤ (boundaryCayleyRatDerivativeSource p).length := boundary_cayley_rat_trim_length_le _
      _ = 4 := boundary_cayley_rat_derivative_source_length p
      _ ≤ 5 := by decide
  exact ⟨boundary_cayley_rat_source_polynomial p,boundary_cayley_rat_derivative_source p,
    boundary_cayley_rat_euclid_complete_certificate _ _ hT hD⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

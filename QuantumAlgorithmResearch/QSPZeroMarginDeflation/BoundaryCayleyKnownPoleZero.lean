module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
public import Qatlib.Concepts.LaurentPolys.BoundaryCanon.DeflatedSchwarzAndFilterComp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The saturated route returns the actual three-entry zero array. Saturation
is a property of the original input on the whole circle, not the assertion
that the input polynomial is zero. No positive-origin or zero-free assertion
is made for the resulting zero complement. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The actual materialized zero array, with all three stored pairs, decodes to zero. -/
theorem boundary_cayley_zero_array_polynomial :
    boundaryCayleyArrayPolynomial boundaryCayleyZeroArray = 0 := by
  simp [boundaryCayleyArrayPolynomial, boundaryCayleyZeroArray, generalFloorInput,
    laurentCoefficientPolynomial, gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ,
    Complex.mk_eq_add_mul_I]

/-- The exact numeric zero-defect test gives saturation of the ORIGINAL input
at every circle point, with the omitted point checked directly. -/
theorem boundary_cayley_saturated_circle_norm (p : BoundaryCayleyInput)
    (hs : boundaryCayleySaturatedTest p) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 := by
  obtain ⟨hD, hq⟩ := hs
  have hDr : (0 : ℝ) < p.denominator := by exact_mod_cast hD
  by_cases hz1 : z = 1
  · subst z
    have he := boundary_cayley_original_defect_one p hD
    rw [hq] at he
    simp only [Int.cast_zero] at he
    have hn := (mul_eq_zero.mp he).resolve_left (ne_of_gt (sq_pos_of_pos hDr))
    nlinarith only [hn, norm_nonneg ((boundaryCayleyInputPolynomial p).eval 1)]
  · let t := (Complex.I * (1 + z) / (1 - z)).re
    have hzero : boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p) = 0 := by
      rw [hq]
      simp [boundaryCayleyQuarticPolynomial]
    have he := boundary_cayley_original_defect p hD t
    rw [hzero, eval₂_zero] at he
    have hfactor : (p.denominator : ℝ) ^ 2 * (t ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    have hn := (mul_eq_zero.mp he.symm).resolve_left hfactor
    have hpoint : boundaryCayleyPoint t = z := boundary_cayley_point_inverse z hz hz1
    rw [hpoint] at hn
    nlinarith only [hn, norm_nonneg ((boundaryCayleyInputPolynomial p).eval z)]

/-- The zero alternative of the existing canonical specification is the right
normalization in the fully saturated branch. -/
theorem boundary_cayley_saturated_canonical (p : BoundaryCayleyInput)
    (hs : boundaryCayleySaturatedTest p) :
    BoundaryCanonical (boundaryCayleyInputPolynomial p) 0 2 := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  intro z hz
  simp [boundary_cayley_saturated_circle_norm p hs z hz]

/-- Complete frozen KnownPole G3: actual zero decoding, canonical zero,
zero residual for the original input, and uniqueness of every canonical comparison. -/
theorem boundary_cayley_saturated_certificate :
    ∀ p : BoundaryCayleyInput, boundaryCayleySaturatedTest p →
      boundaryCayleyArrayPolynomial boundaryCayleyZeroArray = 0 ∧
      BoundaryCanonical (boundaryCayleyInputPolynomial p) 0 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (boundaryCayleyInputPolynomial p)
          (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray) z = 0) ∧
      (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 → S = 0) := by
  intro p hs
  have hc := boundary_cayley_saturated_canonical p hs
  refine ⟨boundary_cayley_zero_array_polynomial, hc, ?_, ?_⟩
  · intro z hz
    rw [boundary_cayley_zero_array_polynomial]
    simp [circleResidual, boundary_cayley_saturated_circle_norm p hs z hz]
  · intro S hS
    exact Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_unique
      (boundaryCayleyInputPolynomial p) 0 S 2 hc hS

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

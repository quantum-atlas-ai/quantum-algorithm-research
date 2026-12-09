module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCircle
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Whole-block geometry at the omitted Cayley point. The u=0 branch has
one explicit pole root and one unit-circle root; their root multiset retains
both copies when the second root also equals one. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Positive origin squared norm also excludes a zero conjugate coefficient. -/
theorem boundary_cayley_pole_denominator_ne_zero (b : BoundaryCayleyBlock)
    (hu : b.u = 0) (hS : 0 < boundaryCayleyOriginSq b) :
    (b.w : ℂ) - (b.v : ℂ) * Complex.I ≠ 0 := by
  have h0 : (b.w : ℂ) + (b.v : ℂ) * Complex.I ≠ 0 := by
    simpa only [hu, sub_zero] using boundary_cayley_origin_ne_zero b hS
  have hc : star ((b.w : ℂ) + (b.v : ℂ) * Complex.I) =
      (b.w : ℂ) - (b.v : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  rw [← hc]
  exact star_ne_zero.mpr h0

/-- The second linear root is a quotient of equal-norm conjugates. -/
theorem boundary_cayley_pole_root_norm (b : BoundaryCayleyBlock)
    (hu : b.u = 0) (hS : 0 < boundaryCayleyOriginSq b) :
    ‖boundaryCayleyPoleRoot b‖ = 1 := by
  have hc : (b.w : ℂ) + (b.v : ℂ) * Complex.I =
      star ((b.w : ℂ) - (b.v : ℂ) * Complex.I) := by
    simp [sub_eq_add_neg]
  rw [boundaryCayleyPoleRoot, hc, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (boundary_cayley_pole_denominator_ne_zero b hu hS))

/-- Exact factorization, including rho=1 and hence a double pole root. -/
theorem boundary_cayley_pole_factor (b : BoundaryCayleyBlock)
    (hu : b.u = 0) (hS : 0 < boundaryCayleyOriginSq b) :
    boundaryCayleyReverse b =
      C ((b.w : ℂ) - (b.v : ℂ) * Complex.I) *
        ((X - C (1 : ℂ)) * (X - C (boundaryCayleyPoleRoot b))) := by
  have hc := boundary_cayley_pole_denominator_ne_zero b hu hS
  apply Polynomial.funext
  intro z
  simp only [boundaryCayleyReverse, eval_add, eval_sub, eval_mul, eval_C, eval_X,
    eval_pow, hu, sub_zero, zero_add, boundaryCayleyPoleRoot]
  push_cast
  field_simp [hc]
  ring

/-- The omitted point is an actual zero in this branch. -/
theorem boundary_cayley_pole_eval_one (b : BoundaryCayleyBlock) (hu : b.u = 0) :
    (boundaryCayleyReverse b).eval 1 = 0 := by
  simp [boundary_cayley_reverse_eval_one, hu]

/-- Root equality is a multiset equality and keeps both copies when rho=1. -/
theorem boundary_cayley_pole_roots (b : BoundaryCayleyBlock)
    (hu : b.u = 0) (hS : 0 < boundaryCayleyOriginSq b) :
    (boundaryCayleyReverse b).roots =
      ({(1 : ℂ)} : Multiset ℂ) + {boundaryCayleyPoleRoot b} := by
  rw [boundary_cayley_pole_factor b hu hS,
    roots_C_mul _ (boundary_cayley_pole_denominator_ne_zero b hu hS),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

/-- Every complex zero, including the omitted point, has unit norm. -/
theorem boundary_cayley_pole_allroot_norm (b : BoundaryCayleyBlock)
    (hu : b.u = 0) (hS : 0 < boundaryCayleyOriginSq b)
    (z : ℂ) (hz : (boundaryCayleyReverse b).eval z = 0) : ‖z‖ = 1 := by
  rw [boundary_cayley_pole_factor b hu hS] at hz
  simp only [eval_mul, eval_C, eval_sub, eval_X] at hz
  have hf := (mul_eq_zero.mp hz).resolve_left (boundary_cayley_pole_denominator_ne_zero b hu hS)
  rcases mul_eq_zero.mp hf with h1 | hroot
  · rw [sub_eq_zero.mp h1]
    norm_num
  · rw [sub_eq_zero.mp hroot]
    exact boundary_cayley_pole_root_norm b hu hS

/-- Complete local pole G2, with no positive-u or simple-root assumption. -/
theorem boundary_cayley_pole_geometry_certificate :
    ∀ b : BoundaryCayleyBlock, b.u = 0 → 0 < boundaryCayleyOriginSq b →
      (boundaryCayleyReverse b).eval 1 = 0 ∧
      (boundaryCayleyNormalized b).eval 0 = 1 ∧
      ‖boundaryCayleyPoleRoot b‖ = 1 ∧
      (boundaryCayleyReverse b).roots =
        ({(1 : ℂ)} : Multiset ℂ) + {boundaryCayleyPoleRoot b} ∧
      ∀ z : ℂ, (boundaryCayleyReverse b).eval z = 0 → ‖z‖ = 1 := by
  intro b hu hS
  exact ⟨boundary_cayley_pole_eval_one b hu,
    boundary_cayley_normalized_eval_zero b hS,
    boundary_cayley_pole_root_norm b hu hS,
    boundary_cayley_pole_roots b hu hS,
    boundary_cayley_pole_allroot_norm b hu hS⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact semantics and algebraic soundness of the finite integer quartic-square
recognizer. Its two equality tests recover the complete polynomial identity;
no root list or caller-supplied polynomial-square certificate is required. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- The root-free integer square producer succeeds exactly on its own test and
returns precisely its computed candidate. -/
theorem boundary_cayley_square_eq_some_iff (q : BoundaryCayleyQuartic)
    (b : BoundaryCayleyBlock) :
    boundaryCayleySquare? q = some b ↔
      boundaryCayleySquareTest q ∧ b = boundaryCayleyCandidate q := by
  by_cases ht : boundaryCayleySquareTest q
  · simp [boundaryCayleySquare?, ht, eq_comm]
  · simp [boundaryCayleySquare?, ht]

/-- Recognition succeeds exactly when the actual denominator and the actual
integer defect pass the tests; its block is not supplied by the caller. -/
theorem boundary_cayley_recognize_eq_some_iff (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) :
    boundaryCayleyRecognize p = some b ↔
      0 < p.denominator ∧
      b = boundaryCayleyCandidate (boundaryCayleyDefect p) ∧
      boundaryCayleySquareTest (boundaryCayleyDefect p) := by
  by_cases hD : 0 < p.denominator
  · simp only [boundaryCayleyRecognize, if_pos hD, boundary_cayley_square_eq_some_iff]
    exact ⟨fun h => ⟨hD, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  · simp [boundaryCayleyRecognize, hD]

/-- Complete local G1: successful execution exposes the denominator test, the
exact returned candidate, and the tests on the original input's defect. -/
theorem boundary_cayley_recognize_success :
    ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
      boundaryCayleyRecognize p = some b →
        0 < p.denominator ∧
        b = boundaryCayleyCandidate (boundaryCayleyDefect p) ∧
        boundaryCayleySquareTest (boundaryCayleyDefect p) := by
  intro p b h
  exact (boundary_cayley_recognize_eq_some_iff p b).1 h

/-- Every accepted quartic yields a genuinely positive quadratic leading term. -/
theorem boundary_cayley_candidate_u_pos (q : BoundaryCayleyQuartic)
    (h : boundaryCayleySquareTest q) :
    0 < (boundaryCayleyCandidate q).u := by
  have hA : 0 < q.c4 := h.1
  change 0 < 8*q.c4^2
  positivity

/-- The integer discriminant is an explicit nonnegative multiple of the
recognizer's final test. Repeated real roots are permitted. -/
theorem boundary_cayley_candidate_discriminant_nonneg (q : BoundaryCayleyQuartic)
    (h : boundaryCayleySquareTest q) :
    0 ≤ (boundaryCayleyCandidate q).v^2 -
      4*(boundaryCayleyCandidate q).u*(boundaryCayleyCandidate q).w := by
  have hd : 0 ≤ 3*q.c3^2-8*q.c4*q.c2 := h.2.2.2
  change 0 ≤ (4*q.c4*q.c3)^2 - 4*(8*q.c4^2)*(4*q.c4*q.c2-q.c3^2)
  calc
    0 ≤ 16*q.c4^2*(3*q.c3^2-8*q.c4*q.c2) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg q.c4)) hd
    _ = (4*q.c4*q.c3)^2 - 4*(8*q.c4^2)*(4*q.c4*q.c2-q.c3^2) := by ring

private theorem originSq_pos_of_discriminant (b : BoundaryCayleyBlock)
    (hu : 0 < b.u) (hd : 0 ≤ b.v^2-4*b.u*b.w) :
    0 < boundaryCayleyOriginSq b := by
  change 0 < (b.w-b.u)^2+b.v^2
  by_contra h
  have hwu : b.w = b.u := by nlinarith [sq_nonneg (b.w-b.u), sq_nonneg b.v]
  have hv : b.v = 0 := by nlinarith [sq_nonneg (b.w-b.u), sq_nonneg b.v]
  rw [hwu, hv] at hd
  nlinarith [sq_pos_of_pos hu]

/-- Accepted candidates have a nonzero reverse-Cayley origin, so normalization
at zero never divides by zero. -/
theorem boundary_cayley_candidate_originSq_pos (q : BoundaryCayleyQuartic)
    (h : boundaryCayleySquareTest q) :
    0 < boundaryCayleyOriginSq (boundaryCayleyCandidate q) := by
  exact originSq_pos_of_discriminant _
    (boundary_cayley_candidate_u_pos q h)
    (boundary_cayley_candidate_discriminant_nonneg q h)

/-- Complete local G2: the two actual integer equality tests recover the
entire quartic square, including its linear and constant coefficients. -/
theorem boundary_cayley_square_identity :
    ∀ q : BoundaryCayleyQuartic, boundaryCayleySquareTest q →
      C (64*q.c4^3) * boundaryCayleyQuarticPolynomial q =
        boundaryCayleyQuadratic (boundaryCayleyCandidate q)^2 := by
  intro q h
  have h1 := congrArg (C : ℤ → Polynomial ℤ) h.2.1
  have h0 := congrArg (C : ℤ → Polynomial ℤ) h.2.2.1
  dsimp [boundaryCayleyQuarticPolynomial, boundaryCayleyQuadratic,
    boundaryCayleyCandidate]
  simp only [map_mul, map_pow, map_sub, C_ofNat] at h1 h0 ⊢
  linear_combination h0 + 8 * C q.c4 * X * h1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

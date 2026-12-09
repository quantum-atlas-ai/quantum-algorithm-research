module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEuclidModel
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring

/-! Exact interpretation of the recovered computational dense rational words.
Only the decoder uses mathematical polynomials; list arithmetic still executes
without Polynomial division/gcd or a classical equality oracle. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Splitting off a constant coefficient does not hide zero tails. -/
theorem boundary_cayley_rat_cons_zero_iff (c : ℚ) (cs : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (c::cs) = 0 ↔ c = 0 ∧ boundaryCayleyRatPolynomial cs = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    simp [boundaryCayleyRatPolynomial] at hc
    have hm : X * boundaryCayleyRatPolynomial cs = 0 := by
      simpa only [boundaryCayleyRatPolynomial, hc, map_zero, zero_add] using h
    exact ⟨hc, (mul_eq_zero.mp hm).resolve_left Polynomial.X_ne_zero⟩
  · rintro ⟨rfl,h⟩
    simp [boundaryCayleyRatPolynomial,h]

/-- Actual list addition decodes as polynomial addition, even without trimming. -/
theorem boundary_cayley_rat_add_polynomial (a b : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatAdd a b) =
      boundaryCayleyRatPolynomial a + boundaryCayleyRatPolynomial b := by
  induction a generalizing b with
  | nil => simp [boundaryCayleyRatAdd,boundaryCayleyRatPolynomial]
  | cons c cs ih =>
    cases b with
    | nil => simp [boundaryCayleyRatAdd,boundaryCayleyRatPolynomial]
    | cons d ds =>
      simp only [boundaryCayleyRatAdd,boundaryCayleyRatPolynomial]
      rw [ih,map_add]
      ring

/-- Scaling need not produce normalized words, but its decoding is exact. -/
theorem boundary_cayley_rat_scale_polynomial (c : ℚ) (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatScale c a) =
      C c * boundaryCayleyRatPolynomial a := by
  induction a with
  | nil => simp [boundaryCayleyRatScale,boundaryCayleyRatPolynomial]
  | cons d ds ih =>
    change C (c*d) + X*boundaryCayleyRatPolynomial (boundaryCayleyRatScale c ds) =
      C c * (C d+X*boundaryCayleyRatPolynomial ds)
    rw [map_mul,ih]
    ring

theorem boundary_cayley_rat_sub_polynomial (a b : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatSub a b) =
      boundaryCayleyRatPolynomial a - boundaryCayleyRatPolynomial b := by
  rw [boundaryCayleyRatSub,boundary_cayley_rat_add_polynomial,
    boundary_cayley_rat_scale_polynomial]
  simp [sub_eq_add_neg]

/-- Explicit zero prefixing is multiplication by X to the actual shift. -/
theorem boundary_cayley_rat_shift_polynomial (k : ℕ) (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatShift k a) =
      X^k * boundaryCayleyRatPolynomial a := by
  induction k with
  | zero => simp [boundaryCayleyRatShift]
  | succ k ih =>
    change C 0 + X*boundaryCayleyRatPolynomial (boundaryCayleyRatShift k a) =
      X^(k+1)*boundaryCayleyRatPolynomial a
    rw [map_zero,zero_add,ih,pow_succ]
    ring

/-- Trimming changes no represented polynomial. -/
theorem boundary_cayley_rat_trim_polynomial (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatPolynomial (boundaryCayleyRatTrim a) = boundaryCayleyRatPolynomial a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    by_cases ht : boundaryCayleyRatTrim cs = []
    · have hp : boundaryCayleyRatPolynomial cs = 0 := by rw [← ih,ht]; rfl
      by_cases hc : c = 0
      · simp [boundaryCayleyRatTrim,ht,hc,boundaryCayleyRatPolynomial,hp]
      · simp [boundaryCayleyRatTrim,ht,hc,boundaryCayleyRatPolynomial,hp]
    · simp only [boundaryCayleyRatTrim,if_neg ht,boundaryCayleyRatPolynomial,ih]

/-- The normalizer is idempotent on arbitrary raw inputs. -/
theorem boundary_cayley_rat_trim_idempotent (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatTrim (boundaryCayleyRatTrim a) = boundaryCayleyRatTrim a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    by_cases ht : boundaryCayleyRatTrim cs = []
    · by_cases hc : c = 0 <;> simp [boundaryCayleyRatTrim,ht,hc]
    · simp [boundaryCayleyRatTrim,ht,ih]

/-- Trimming never lengthens the actual list. -/
theorem boundary_cayley_rat_trim_length_le (a : BoundaryCayleyRatWords) :
    (boundaryCayleyRatTrim a).length ≤ a.length := by
  induction a with
  | nil => simp [boundaryCayleyRatTrim]
  | cons c cs ih =>
    by_cases ht : boundaryCayleyRatTrim cs = []
    · by_cases hc : c = 0 <;> simp [boundaryCayleyRatTrim,ht,hc]
    · simpa only [boundaryCayleyRatTrim,if_neg ht,List.length_cons] using Nat.succ_le_succ ih

/-- Zero interpretation is detected by the actual finite normalizer. -/
theorem boundary_cayley_rat_trim_eq_nil_iff (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatTrim a = [] ↔ boundaryCayleyRatPolynomial a = 0 := by
  induction a with
  | nil => simp [boundaryCayleyRatTrim,boundaryCayleyRatPolynomial]
  | cons c cs ih =>
    by_cases ht : boundaryCayleyRatTrim cs = []
    · have hp := ih.mp ht
      by_cases hc : c = 0
      · simp [boundaryCayleyRatTrim,ht,hc,boundaryCayleyRatPolynomial,hp]
      · simp [boundaryCayleyRatTrim,ht,hc,boundaryCayleyRatPolynomial,hp]
    · have hp : boundaryCayleyRatPolynomial (c::cs) ≠ 0 := by
        intro h
        exact ht (ih.mpr ((boundary_cayley_rat_cons_zero_iff c cs).mp h).2)
      simp [boundaryCayleyRatTrim,ht,hp]

/-- Coefficient access respects the literal ascending list convention. -/
theorem boundary_cayley_rat_polynomial_coeff (a : BoundaryCayleyRatWords) (n : ℕ) :
    (boundaryCayleyRatPolynomial a).coeff n = a.getD n 0 := by
  induction a generalizing n with
  | nil => simp [boundaryCayleyRatPolynomial]
  | cons c cs ih =>
    cases n with
    | zero => simp [boundaryCayleyRatPolynomial]
    | succ n => simpa [boundaryCayleyRatPolynomial] using ih n

/-- Full Euclid G1, with every normalization and arithmetic clause preserved. -/
theorem boundary_cayley_rat_algebra_certificate :
    (∀ a : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatTrim a) = boundaryCayleyRatPolynomial a ∧
      boundaryCayleyRatTrim (boundaryCayleyRatTrim a) = boundaryCayleyRatTrim a ∧
      (boundaryCayleyRatTrim a).length ≤ a.length ∧
      (boundaryCayleyRatTrim a = [] ↔ boundaryCayleyRatPolynomial a = 0)) ∧
    (∀ a b : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatAdd a b) =
        boundaryCayleyRatPolynomial a + boundaryCayleyRatPolynomial b) ∧
    (∀ (c : ℚ) (a : BoundaryCayleyRatWords),
      boundaryCayleyRatPolynomial (boundaryCayleyRatScale c a) =
        C c * boundaryCayleyRatPolynomial a) ∧
    (∀ a b : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatSub a b) =
        boundaryCayleyRatPolynomial a - boundaryCayleyRatPolynomial b) ∧
    (∀ (k : ℕ) (a : BoundaryCayleyRatWords),
      boundaryCayleyRatPolynomial (boundaryCayleyRatShift k a) =
        X^k * boundaryCayleyRatPolynomial a) := by
  refine ⟨?_,boundary_cayley_rat_add_polynomial,boundary_cayley_rat_scale_polynomial,
    boundary_cayley_rat_sub_polynomial,boundary_cayley_rat_shift_polynomial⟩
  intro a
  exact ⟨boundary_cayley_rat_trim_polynomial a,boundary_cayley_rat_trim_idempotent a,
    boundary_cayley_rat_trim_length_le a,boundary_cayley_rat_trim_eq_nil_iff a⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

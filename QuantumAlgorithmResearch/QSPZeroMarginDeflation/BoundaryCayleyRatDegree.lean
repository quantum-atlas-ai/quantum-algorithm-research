module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatAlgebra

/-! Degree and leading-coefficient bridges for the actual dense rational lists. -/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Raw coefficient lists have degree strictly below their length. -/
theorem boundary_cayley_rat_degree_lt_length (a : BoundaryCayleyRatWords) :
    (boundaryCayleyRatPolynomial a).degree < (a.length : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [boundary_cayley_rat_polynomial_coeff]
  exact List.getD_eq_default a 0 hn

/-- A nonempty normalized list ends in a nonzero coefficient. -/
theorem boundary_cayley_rat_normalized_last_ne_zero (a : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hne : a ≠ []) : a.getLastD 0 ≠ 0 := by
  induction a with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    by_cases ht : boundaryCayleyRatTrim cs = []
    · by_cases hc : c = 0
      · simp [boundaryCayleyRatTrim, ht, hc] at ha
      · have hs : cs = [] := by
          simpa [boundaryCayleyRatTrim, ht, hc] using ha.symm
        subst cs
        simpa using hc
    · have hs : boundaryCayleyRatTrim cs = cs := by
        simpa [boundaryCayleyRatTrim, ht] using ha
      have hcs : cs ≠ [] := by intro h; exact ht (hs.trans h)
      simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hcs]
        using ih hs hcs

/-- The final dense coefficient agrees with the indexed coefficient. -/
theorem boundary_cayley_rat_getD_last (a : BoundaryCayleyRatWords) :
    a.getD (a.length - 1) 0 = a.getLastD 0 := by
  rw [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]

/-- Normalization makes the last index the polynomial degree. -/
theorem boundary_cayley_rat_normalized_degree (a : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hne : a ≠ []) :
    (boundaryCayleyRatPolynomial a).degree = ((a.length - 1 : ℕ) : WithBot ℕ) := by
  apply degree_eq_of_le_of_coeff_ne_zero
  · apply (degree_le_iff_coeff_zero _ _).mpr
    intro n hn
    rw [boundary_cayley_rat_polynomial_coeff]
    apply List.getD_eq_default
    have h : a.length - 1 < n := by exact_mod_cast hn
    omega
  · rw [boundary_cayley_rat_polynomial_coeff, boundary_cayley_rat_getD_last]
    exact boundary_cayley_rat_normalized_last_ne_zero a ha hne

/-- Normalized leading coefficients are the actual last list entries. -/
theorem boundary_cayley_rat_normalized_leading (a : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hne : a ≠ []) :
    (boundaryCayleyRatPolynomial a).leadingCoeff = a.getLastD 0 := by
  rw [leadingCoeff, natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree a ha hne),
    boundary_cayley_rat_polynomial_coeff, boundary_cayley_rat_getD_last]

/-- A nonempty normalized list represents a nonzero polynomial. -/
theorem boundary_cayley_rat_normalized_polynomial_ne_zero (a : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hne : a ≠ []) :
    boundaryCayleyRatPolynomial a ≠ 0 := by
  intro h
  exact hne (ha.symm.trans ((boundary_cayley_rat_trim_eq_nil_iff a).mpr h))

/-- One actual shifted leading-term subtraction strictly shortens its normalized remainder. -/
theorem boundary_cayley_rat_cancel_length (a b : BoundaryCayleyRatWords)
    (ha : boundaryCayleyRatTrim a = a) (hb : boundaryCayleyRatTrim b = b)
    (hane : a ≠ []) (hbne : b ≠ []) (hle : b.length ≤ a.length) :
    (boundaryCayleyRatTrim (boundaryCayleyRatSub a
      (boundaryCayleyRatShift (a.length - b.length)
        (boundaryCayleyRatScale (a.getLastD 0 / b.getLastD 0) b)))).length < a.length := by
  have halast := boundary_cayley_rat_normalized_last_ne_zero a ha hane
  have hblast := boundary_cayley_rat_normalized_last_ne_zero b hb hbne
  have hc : a.getLastD 0 / b.getLastD 0 ≠ 0 := div_ne_zero halast hblast
  have hap : boundaryCayleyRatPolynomial a ≠ 0 :=
    boundary_cayley_rat_normalized_polynomial_ne_zero a ha hane
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
  have hdeg : (boundaryCayleyRatPolynomial a).degree =
      (X ^ (a.length - b.length) *
        (C (a.getLastD 0 / b.getLastD 0) * boundaryCayleyRatPolynomial b)).degree := by
    rw [degree_mul, degree_mul, degree_X_pow, degree_C hc,
      boundary_cayley_rat_normalized_degree a ha hane,
      boundary_cayley_rat_normalized_degree b hb hbne]
    norm_cast
    omega
  have hlc : (boundaryCayleyRatPolynomial a).leadingCoeff =
      (X ^ (a.length - b.length) *
        (C (a.getLastD 0 / b.getLastD 0) * boundaryCayleyRatPolynomial b)).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_pow, leadingCoeff_C,
      boundary_cayley_rat_normalized_leading a ha hane,
      boundary_cayley_rat_normalized_leading b hb hbne, one_mul,
      div_mul_cancel₀ _ hblast]
  let r := boundaryCayleyRatTrim (boundaryCayleyRatSub a
    (boundaryCayleyRatShift (a.length - b.length)
      (boundaryCayleyRatScale (a.getLastD 0 / b.getLastD 0) b)))
  have hdrop : (boundaryCayleyRatPolynomial r).degree <
      (boundaryCayleyRatPolynomial a).degree := by
    dsimp only [r]
    rw [boundary_cayley_rat_trim_polynomial, boundary_cayley_rat_sub_polynomial,
      boundary_cayley_rat_shift_polynomial, boundary_cayley_rat_scale_polynomial]
    exact degree_sub_lt hdeg hap hlc
  change r.length < a.length
  by_cases hr : r = []
  · rw [hr, List.length_nil]
    exact List.length_pos_iff.mpr hane
  · have hnorm : boundaryCayleyRatTrim r = r := boundary_cayley_rat_trim_idempotent _
    rw [boundary_cayley_rat_normalized_degree r hnorm hr,
      boundary_cayley_rat_normalized_degree a ha hane] at hdrop
    have hlt : r.length - 1 < a.length - 1 := WithBot.coe_lt_coe.mp hdrop
    have hrpos : 0 < r.length := List.length_pos_iff.mpr hr
    omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

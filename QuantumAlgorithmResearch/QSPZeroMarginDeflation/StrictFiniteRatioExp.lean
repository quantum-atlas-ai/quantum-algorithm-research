import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioReference
set_option backward.isDefEq.respectTransparency false
/-! The negative-conjugate half logarithm uses the same real-part budget;
large imaginary phase never becomes a magnitude bound for the exp kernel. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem neg_conj_dist (x y : ℂ) : ‖-star x - -star y‖ = ‖x-y‖ := by
  rw [neg_sub_neg, ← star_sub, norm_star, norm_sub_rev]

/-- G512: finite exp of the actual negative conjugate, with absolute error. -/
theorem strict_finite_ratio_exp_error (d k u a b : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x - (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j‖ ≤
      1/(2:ℝ)^(b+2*(u+1)+3)) :
    ‖gaussianScalarDecode b (gaussianSplitExp a (strictFiniteRatioNegConj x) (u+2) b) -
      Complex.exp (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j))‖ ≤ 3/(2:ℝ)^b := by
  let z := -star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j)
  let y := strictFiniteRatioNegConj x
  let E := 1/(2:ℝ)^(b+2*(u+1)+3)
  have hz : |z.re| ≤ (u:ℝ)+1 := by
    simpa only [z,Complex.star_def,Complex.neg_re,Complex.conj_re,abs_neg] using
      strict_finite_half_real_bound d k u p hP j
  have hE : E ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have he : ‖gaussianScalarDecode a y-z‖ ≤ E := by
    rw [strict_finite_ratio_neg_decode,neg_conj_dist]
    exact hx
  have htransfer := gaussian_real_abs_transfer (gaussianScalarDecode a y) z ((u:ℝ)+1) E hz he
  have habs : |(gaussianScalarDecode a y).re| ≤ ((u+2:ℕ):ℝ) := by push_cast; linarith
  have hlocal := gaussian_split_exp_error a (u+2) b y habs
  have hpert := gaussian_exp_error_of_real_bound z (gaussianScalarDecode a y)
    (u+1:ℕ) E (by simpa only [Nat.cast_add,Nat.cast_one] using (abs_le.mp hz).2) he hE
  have hquant : 2*Real.exp ((u+1:ℕ):ℝ)*E ≤ (1/4:ℝ)/(2:ℝ)^b := by
    calc
      _ ≤ 2*(2:ℝ)^(2*(u+1))*E := by gcongr; exact gaussian_exp_nat_real_bound (u+1)
      _ = _ := by dsimp only [E]; rw [pow_add,pow_add]; norm_num; field_simp; ring
  have ht := dist_triangle (gaussianScalarDecode b (gaussianSplitExp a y (u+2) b))
    (Complex.exp (gaussianScalarDecode a y)) (Complex.exp z)
  simp only [dist_eq_norm] at ht
  have hh := hpert.trans hquant
  change ‖gaussianScalarDecode b (gaussianSplitExp a y (u+2) b)-Complex.exp z‖ ≤ 3/(2:ℝ)^b
  calc
    _ ≤ _ := ht
    _ ≤ 2/(2:ℝ)^b+(1/4:ℝ)/(2:ℝ)^b := add_le_add hlocal hh
    _ = (9/4:ℝ)/(2:ℝ)^b := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

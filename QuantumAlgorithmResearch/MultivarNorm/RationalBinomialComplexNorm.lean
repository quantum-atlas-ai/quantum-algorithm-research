module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSqrt
/-! # Relative norm enclosures from one integer square root -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The next rational grid point is strictly above the exact square root. -/
theorem rational_binomial_sqrt_up (q : ℚ) (N : ℕ) (hN : 0 < N) :
    q < (rationalBinomialSqrtDown q N + 1/(N : ℚ))^2 := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  let m : ℕ := ⌊q * (N : ℚ)^2⌋₊
  let k : ℕ := Nat.sqrt m
  have hs : (m : ℚ)+1 ≤ ((k : ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
  have hf : q * (N : ℚ)^2 < (m : ℚ)+1 := Nat.lt_floor_add_one _
  change q < ((k : ℚ)/N + 1/(N : ℚ))^2
  rw [← add_div, div_pow]
  exact (lt_div_iff₀ (sq_pos_of_pos hNq)).2 (hf.trans_le hs)

/-- Squared complex norms are exact rational expressions in the input coordinates. -/
theorem rational_binomial_complex_norm_sq (c : ℚ × ℚ) :
    ‖rationalBinomialComplex c‖^2 = (rationalBinomialComplexSquare c : ℝ) := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, rationalBinomialComplex, rationalBinomialComplexSquare, pow_two]

theorem rational_binomial_complex_size_bounds (c : ℚ × ℚ) :
    0 ≤ rationalBinomialComplexSize c ∧
    rationalBinomialComplexSquare c ≤ rationalBinomialComplexSize c ^ 2 ∧
    (rationalBinomialComplexSize c : ℝ) ≤ 2*‖rationalBinomialComplex c‖ := by
  have ha := abs_nonneg c.1
  have hb := abs_nonneg c.2
  refine ⟨add_nonneg ha hb, ?_, ?_⟩
  · unfold rationalBinomialComplexSquare rationalBinomialComplexSize
    nlinarith only [sq_abs c.1, sq_abs c.2, mul_nonneg ha hb]
  · have hr := Complex.abs_re_le_norm (rationalBinomialComplex c)
    have hi := Complex.abs_im_le_norm (rationalBinomialComplex c)
    simp only [rationalBinomialComplex, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
      sub_zero] at hr hi
    simp only [rationalBinomialComplexSize, rationalBinomialComplex, Rat.cast_add, Rat.cast_abs]
    linarith only [hr, hi]

theorem rational_binomial_complex_size_zero (c : ℚ × ℚ)
    (h : rationalBinomialComplexSize c = 0) : c = (0,0) := by
  have h1 := abs_nonneg c.1
  have h2 := abs_nonneg c.2
  have ha : |c.1| = 0 := by dsimp [rationalBinomialComplexSize] at h; linarith
  have hb : |c.2| = 0 := by dsimp [rationalBinomialComplexSize] at h; linarith
  exact Prod.ext (abs_eq_zero.mp ha) (abs_eq_zero.mp hb)

/-- Homogeneous norm bounds remain relative even for arbitrarily small coefficients. -/
theorem rational_binomial_complex_upper (c : ℚ × ℚ) (ε : ℚ) (hε : 0 < ε) :
    ‖rationalBinomialComplex c‖ ≤ (rationalBinomialComplexUpper c ε : ℝ) ∧
    (rationalBinomialComplexUpper c ε : ℝ) ≤ (1+(ε : ℝ))*‖rationalBinomialComplex c‖ := by
  obtain ⟨hs0,hqs,hsize⟩ := rational_binomial_complex_size_bounds c
  by_cases hs : rationalBinomialComplexSize c = 0
  · have hc := rational_binomial_complex_size_zero c hs
    subst c
    simp [rationalBinomialComplexUpper, rationalBinomialComplexSize, rationalBinomialComplex]
  have hsp : 0 < rationalBinomialComplexSize c := lt_of_le_of_ne hs0 (Ne.symm hs)
  let s := rationalBinomialComplexSize c
  let q := rationalBinomialComplexSquare c / s^2
  let N := rationalBinomialGrid ε
  let l := rationalBinomialSqrtDown q N
  have hq0 : 0 ≤ q := by dsimp [q, rationalBinomialComplexSquare]; positivity
  have hq1 : q ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hsp)).2 (by simpa using hqs)
  obtain ⟨hN,_,hsmall⟩ := rational_binomial_grid ε hε
  have hNp : 0 < N := by dsimp [N]; omega
  obtain ⟨hl0,hlsq,_⟩ := rational_binomial_sqrt_down q N hq0 hq1 hNp
  have husq := (rational_binomial_sqrt_up q N hNp).le
  have hn : (0 : ℝ) < N := by exact_mod_cast hNp
  have hsr : (0 : ℝ) < s := by exact_mod_cast hsp
  have hlr : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  have hnr := rational_binomial_complex_norm_sq c
  have hl2 : (l : ℝ)^2 ≤ ‖rationalBinomialComplex c‖^2 / (s : ℝ)^2 := by
    rw [hnr]
    exact_mod_cast hlsq
  have hu2 : ‖rationalBinomialComplex c‖^2 / (s : ℝ)^2 ≤
      ((l : ℝ)+1/(N : ℝ))^2 := by
    rw [hnr]
    have hr := (Rat.cast_le (K := ℝ)).2 husq
    push_cast at hr
    simpa only [q, l, Rat.cast_div, Rat.cast_pow] using hr
  have hlow : (s : ℝ)*(l : ℝ) ≤ ‖rationalBinomialComplex c‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    have h := (le_div_iff₀ (sq_pos_of_pos hsr)).1 hl2
    nlinarith only [h]
  have hupp : ‖rationalBinomialComplex c‖ ≤ (s : ℝ)*((l : ℝ)+1/(N : ℝ)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    have h := (div_le_iff₀ (sq_pos_of_pos hsr)).1 hu2
    nlinarith only [h]
  have he : ε/(1+ε) ≤ ε := (div_le_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg ε])
  have h2q : 2/(N : ℚ) ≤ ε := by
    have hnq : (0 : ℚ) ≤ N := by positivity
    exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℚ) ≤ 3) hnq).trans
      (hsmall.le.trans he)
  have h2r : 2/(N : ℝ) ≤ (ε : ℝ) := by
    have hr := (Rat.cast_le (K := ℝ)).2 h2q
    push_cast at hr
    exact hr
  change ‖rationalBinomialComplex c‖ ≤ ((s * (l+1/(N : ℚ)) : ℚ) : ℝ) ∧
    ((s * (l+1/(N : ℚ)) : ℚ) : ℝ) ≤ (1+(ε : ℝ))*‖rationalBinomialComplex c‖
  push_cast
  refine ⟨hupp, ?_⟩
  calc
    (s : ℝ)*((l : ℝ)+1/(N : ℝ)) = (s : ℝ)*(l : ℝ)+(s : ℝ)/N := by ring
    _ ≤ ‖rationalBinomialComplex c‖ + 2*‖rationalBinomialComplex c‖/N :=
      add_le_add hlow (div_le_div_of_nonneg_right hsize hn.le)
    _ ≤ ‖rationalBinomialComplex c‖ + (ε : ℝ)*‖rationalBinomialComplex c‖ := by
      apply add_le_add (le_refl _)
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right h2r (norm_nonneg (rationalBinomialComplex c))
    _ = (1+(ε : ℝ))*‖rationalBinomialComplex c‖ := by ring

end QuantumAlgorithmResearch.MultivarNorm

module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexNorm
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCertificate
/-! # Split relative error between norm enclosure and certificate rounding -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The two multiplicative allowances fit inside the user's allowance. -/
theorem rational_binomial_complex_slack (τ : ℚ) (hτ : 0 < τ) :
    0 < rationalBinomialComplexSlack τ ∧
    (1+rationalBinomialComplexSlack τ)^2 ≤ 1+τ := by
  have hden : (0 : ℚ) < 4*(1+τ) := by positivity
  have he : 0 < rationalBinomialComplexSlack τ := div_pos hτ hden
  have he1 : rationalBinomialComplexSlack τ ≤ 1 :=
    (div_le_iff₀ hden).2 (by linarith)
  have heτ : rationalBinomialComplexSlack τ ≤ τ/4 := by
    apply (div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 4)).2
    nlinarith only [sq_nonneg τ]
  refine ⟨he, ?_⟩
  nlinarith only [he, heτ, mul_nonneg he.le (sub_nonneg.mpr he1)]

/-- Rational upper norms and relative slack give a genuinely near-optimal scale. -/
theorem rational_binomial_complex_scale_bounds (d z : ℚ × ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z) :
    0 < rationalBinomialComplexScale d z τ ∧
    quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z) ≤
      (rationalBinomialComplexScale d z τ : ℝ) ∧
    (rationalBinomialComplexScale d z τ : ℝ) ≤ (1+(τ : ℝ))*
      quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z) := by
  let ε := rationalBinomialComplexSlack τ
  let D := rationalBinomialComplexUpper d ε
  let Z := rationalBinomialComplexUpper z ε
  let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
  obtain ⟨hε,he2⟩ := rational_binomial_complex_slack τ hτ
  obtain ⟨hd,hd'⟩ := rational_binomial_complex_upper d ε hε
  obtain ⟨hz,hz'⟩ := rational_binomial_complex_upper z ε hε
  have hD : 0 ≤ D := by exact_mod_cast (norm_nonneg _).trans hd
  have hZ : 0 ≤ Z := by exact_mod_cast (norm_nonneg _).trans hz
  have hB : 0 < B := by
    have hs : (0 : ℝ) < (rationalBinomialComplexSize d : ℝ) +
        (rationalBinomialComplexSize z : ℝ) := by exact_mod_cast hc
    have hds := (rational_binomial_complex_size_bounds d).2.2
    have hzs := (rational_binomial_complex_size_bounds z).2.2
    dsimp [B, quadraticBinomialScale]
    nlinarith only [hs, hds, hzs, norm_nonneg (rationalBinomialComplex d),
      norm_nonneg (rationalBinomialComplex z)]
  have hsum : B ≤ (D : ℝ)+(Z : ℝ)/2 := by
    dsimp [B, quadraticBinomialScale]
    linarith only [hd, hz]
  have hsum' : (D : ℝ)+(Z : ℝ)/2 ≤ (1+(ε : ℝ))*B := by
    dsimp [B, quadraticBinomialScale]
    nlinarith only [hd', hz']
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hsq : (1+(ε : ℝ))^2 ≤ 1+(τ : ℝ) := by exact_mod_cast he2
  have hval : (rationalBinomialComplexScale d z τ : ℝ) =
      (1+(ε : ℝ))*((D : ℝ)+(Z : ℝ)/2) := by
    change (((1+ε)*(|D|+|Z|/2) : ℚ) : ℝ) = (1+(ε : ℝ))*((D : ℝ)+(Z : ℝ)/2)
    simp only [abs_of_nonneg hD, abs_of_nonneg hZ,
      Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
  have hβr : (0 : ℝ) < rationalBinomialComplexScale d z τ := by
    rw [hval]
    exact mul_pos (by positivity) (hB.trans_le hsum)
  refine ⟨by exact_mod_cast hβr, ?_, ?_⟩
  · rw [hval]
    calc
      B ≤ (D : ℝ)+(Z : ℝ)/2 := hsum
      _ ≤ (1+(ε : ℝ))*((D : ℝ)+(Z : ℝ)/2) := by
        nlinarith only [mul_nonneg hεr.le (hB.trans_le hsum).le]
  · rw [hval]
    calc
      _ ≤ (1+(ε : ℝ))*((1+(ε : ℝ))*B) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ = (1+(ε : ℝ))^2*B := by ring
      _ ≤ (1+(τ : ℝ))*B := mul_le_mul_of_nonneg_right hsq hB.le

/-- The common grid has a coefficient-independent numerical bound.
This is a denominator bound, not a claim about the implementation's bit running time. -/
theorem rational_binomial_complex_grid (τ : ℚ) (hτ : 0 < τ) :
    1 ≤ rationalBinomialGrid (rationalBinomialComplexSlack τ) ∧
    (rationalBinomialGrid (rationalBinomialComplexSlack τ) : ℚ) < 16/τ + 22 := by
  have hε := (rational_binomial_complex_slack τ hτ).1
  obtain ⟨hN,hn,_⟩ := rational_binomial_grid _ hε
  have h1 : 1+τ ≠ 0 := ne_of_gt (by positivity : (0 : ℚ) < 1+τ)
  have ht : τ ≠ 0 := ne_of_gt hτ
  have he : 4*(1+rationalBinomialComplexSlack τ)/rationalBinomialComplexSlack τ + 2 =
      16/τ + 22 := by
    unfold rationalBinomialComplexSlack
    field_simp; ring
  exact ⟨hN, by rwa [he] at hn⟩

end QuantumAlgorithmResearch.MultivarNorm

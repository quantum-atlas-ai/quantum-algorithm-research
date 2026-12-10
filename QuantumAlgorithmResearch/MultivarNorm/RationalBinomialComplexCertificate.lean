module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexScale
/-! # Exact complex coefficient correction and executable guard soundness -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The generated pair represents exact complex division by a rational scalar. -/
theorem rational_binomial_complex_internal_eq (d z : ℚ × ℚ) (τ : ℚ) :
    rationalBinomialComplex (rationalBinomialComplexInternal d z τ) =
      rationalBinomialComplex z / (2*(rationalBinomialComplexScale d z τ : ℂ)*
        (rationalBinomialComplexAmplitude d z τ : ℂ)^2) := by
  dsimp only [rationalBinomialComplexInternal, rationalBinomialComplex]
  push_cast
  ring

/-- Generated parameters satisfy the actual complex transfer conditions. -/
theorem rational_binomial_complex_parameters (d z : ℚ × ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z) :
    let β := rationalBinomialComplexScale d z τ
    let t := rationalBinomialComplexAmplitude d z τ
    let u := rationalBinomialComplex (rationalBinomialComplexInternal d z τ)
    0 < β ∧ 0 ≤ t ∧ ‖u‖ ≤ 1 ∧
    (t : ℝ)^2 + ‖rationalBinomialComplex d / (β : ℂ)‖ ≤ 1 ∧
    2*(t : ℂ)^2*u = rationalBinomialComplex z / (β : ℂ) := by
  let ε := rationalBinomialComplexSlack τ
  let D := rationalBinomialComplexUpper d ε
  let Z := rationalBinomialComplexUpper z ε
  obtain ⟨hε,_⟩ := rational_binomial_complex_slack τ hτ
  obtain ⟨hβ,_,_⟩ := rational_binomial_complex_scale_bounds d z τ hτ hc
  have hB : 0 < rationalBinomialNorm D Z :=
    (mul_pos_iff_of_pos_left (by positivity : (0 : ℚ) < 1+ε)).1 hβ
  obtain ⟨_,ht0,hlo,hguard⟩ := rational_binomial_interval D Z ε hε hB
  obtain ⟨hd,_⟩ := rational_binomial_complex_upper d ε hε
  obtain ⟨hz,_⟩ := rational_binomial_complex_upper z ε hε
  have hD0 : 0 ≤ D := by exact_mod_cast (norm_nonneg _).trans hd
  have hZ0 : 0 ≤ Z := by exact_mod_cast (norm_nonneg _).trans hz
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  change |Z|/(2*β) < t^2 at hlo
  rw [abs_of_nonneg hZ0] at hlo
  have ht2 : 0 < t^2 := lt_of_le_of_lt (by positivity) hlo
  have htne : t ≠ 0 := by nlinarith only [ht2]
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  have htr : (0 : ℝ) < (t : ℝ)^2 := by exact_mod_cast ht2
  have hzt : Z ≤ 2*β*t^2 := by
    have hh := (div_lt_iff₀ (by positivity : (0 : ℚ) < 2*β)).1 hlo
    nlinarith only [hh]
  have hztr : (Z : ℝ) ≤ 2*(β : ℝ)*(t : ℝ)^2 := by exact_mod_cast hzt
  have hun : ‖rationalBinomialComplex (rationalBinomialComplexInternal d z τ)‖ ≤ 1 := by
    rw [rational_binomial_complex_internal_eq, norm_div]
    have hden : ‖2*(β : ℂ)*(t : ℂ)^2‖ = 2*(β : ℝ)*(t : ℝ)^2 := by
      simp [norm_pow, Complex.norm_ratCast, sq_abs, abs_of_pos hβr]
    rw [hden]
    apply (div_le_iff₀ (by positivity)).2
    simpa using hz.trans hztr
  refine ⟨hβ,ht0,hun,?_,?_⟩
  · change t^2 + |D/β| ≤ 1 at hguard
    rw [abs_div, abs_of_nonneg hD0, abs_of_pos hβ] at hguard
    have hg : (t : ℝ)^2 + (D : ℝ)/(β : ℝ) ≤ 1 := by exact_mod_cast hguard
    have hd' : ‖rationalBinomialComplex d / (β : ℂ)‖ ≤ (D : ℝ)/(β : ℝ) := by
      rw [norm_div, Complex.norm_ratCast, abs_of_pos hβr]
      exact div_le_div_of_nonneg_right hd hβr.le
    linarith only [hg, hd']
  · rw [rational_binomial_complex_internal_eq]
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htne
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hβ)
    change 2*(t : ℂ)^2*(rationalBinomialComplex z /
      (2*(β : ℂ)*(t : ℂ)^2)) = rationalBinomialComplex z / (β : ℂ)
    field_simp

end QuantumAlgorithmResearch.MultivarNorm

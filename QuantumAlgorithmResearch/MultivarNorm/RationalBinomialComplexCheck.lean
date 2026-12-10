module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexCertificate
/-! # Acceptance of the fully rational complex certificate guard -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Every allowed input produces a guard that accepts; no numerical norm oracle is used. -/
theorem rational_binomial_complex_check (d z : ℚ × ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z) :
    rationalBinomialComplexCheck d z τ = true := by
  obtain ⟨hβ,ht0,hu,_,_⟩ := rational_binomial_complex_parameters d z τ hτ hc
  let ε := rationalBinomialComplexSlack τ
  let D := rationalBinomialComplexUpper d ε
  let Z := rationalBinomialComplexUpper z ε
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  have hε := (rational_binomial_complex_slack τ hτ).1
  have hd := (rational_binomial_complex_upper d ε hε).1
  have hD0 : 0 ≤ D := by exact_mod_cast (norm_nonneg _).trans hd
  have hB : 0 < rationalBinomialNorm D Z :=
    (mul_pos_iff_of_pos_left (by positivity : (0 : ℚ) < 1+ε)).1 hβ
  obtain ⟨_,_,hlo,hguard⟩ := rational_binomial_interval D Z ε hε hB
  change t^2 + |D/β| ≤ 1 at hguard
  rw [abs_div, abs_of_nonneg hD0, abs_of_pos hβ] at hguard
  have hD2 : rationalBinomialComplexSquare d ≤ D^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg (rationalBinomialComplex d))
      (by exact_mod_cast hD0)).2 hd
    rw [rational_binomial_complex_norm_sq] at hh
    exact_mod_cast hh
  have hu2 : rationalBinomialComplexSquare u ≤ 1 := by
    have hh := (sq_le_sq₀ (norm_nonneg (rationalBinomialComplex u))
      (by norm_num : (0 : ℝ) ≤ 1)).2 hu
    rw [rational_binomial_complex_norm_sq, one_pow] at hh
    exact_mod_cast hh
  change |Z|/(2*β) < t^2 at hlo
  have ht2 : 0 < t^2 := lt_of_le_of_lt (by positivity) hlo
  have htne : t ≠ 0 := by nlinarith only [ht2]
  have he : ∀ x : ℚ, 2*t^2*(x/(2*β*t^2)) = x/β := by
    intro x
    field_simp [htne]
  exact decide_eq_true ⟨hβ,ht0,hD0,hD2,hu2,hguard,he z.1,he z.2⟩

end QuantumAlgorithmResearch.MultivarNorm

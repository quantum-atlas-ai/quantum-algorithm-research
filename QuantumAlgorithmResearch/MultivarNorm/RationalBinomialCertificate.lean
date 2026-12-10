module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSqrt
/-! # Rational certificate generation is total on nonzero targets with positive slack -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The square-root interval has width determined solely by relative slack. -/
theorem rational_binomial_interval (d z τ : ℚ) (hτ : 0 < τ)
    (hB : 0 < rationalBinomialNorm d z) :
    let β := rationalBinomialScale d z τ
    let t := rationalBinomialAmplitude d z τ
    0 < β ∧ 0 ≤ t ∧ |z|/(2*β) < t^2 ∧ t^2 + |d/β| ≤ 1 := by
  let B := rationalBinomialNorm d z
  let β := rationalBinomialScale d z τ
  have h1 : (0 : ℚ) < 1+τ := by positivity
  have hβ : 0 < β := mul_pos h1 hB
  have hdB : |d| ≤ B := by
    dsimp [B, rationalBinomialNorm]
    linarith only [abs_nonneg z]
  have hBβ : B < β := by
    change B < (1+τ)*B
    nlinarith only [hτ, hB]
  have hR : 0 ≤ 1 - |d|/β := by
    have h : |d|/β ≤ 1 := (div_le_iff₀ hβ).2 (by simpa using hdB.trans hBβ.le)
    linarith only [h]
  have hR1 : 1 - |d|/β ≤ 1 := by
    linarith only [div_nonneg (abs_nonneg d) hβ.le]
  have hBne : B ≠ 0 := ne_of_gt hB
  have hgap : (1 - |d|/β) - |z|/(2*β) = τ/(1+τ) := by
    calc
      _ = 1 - B/β := by dsimp [B, rationalBinomialNorm]; ring
      _ = τ/(1+τ) := by
        change 1 - B/((1+τ)*B) = τ/(1+τ)
        field_simp [hBne]
        ring
  obtain ⟨hN,hNbound,hNerr⟩ := rational_binomial_grid τ hτ
  obtain ⟨ht0,htupper,hterr⟩ := rational_binomial_sqrt_down
    (1 - |d|/β) (rationalBinomialGrid τ) hR hR1 (by omega)
  have hlow : |z|/(2*β) < rationalBinomialAmplitude d z τ ^ 2 := by
    have he := hterr.trans hNerr
    rw [← hgap] at he
    change |z|/(2*β) < rationalBinomialSqrtDown (1-|d|/β) (rationalBinomialGrid τ)^2
    linarith only [he]
  refine ⟨hβ,ht0,hlow,?_⟩
  rw [abs_div, abs_of_pos hβ]
  change rationalBinomialAmplitude d z τ ^ 2 ≤ 1 - |d|/β at htupper
  linarith only [htupper]

/-- G47: acceptance follows from generated data, with an explicit grid-size bound. -/
theorem rational_binomial_certificate (d z τ : ℚ) (hτ : 0 < τ)
    (hB : 0 < rationalBinomialNorm d z) :
    rationalBinomialCheck d z τ = true ∧ 1 ≤ rationalBinomialGrid τ ∧
    (rationalBinomialGrid τ : ℚ) < 4*(1+τ)/τ + 2 := by
  obtain ⟨hβ,ht0,hlow,hd⟩ := rational_binomial_interval d z τ hτ hB
  let β := rationalBinomialScale d z τ
  let t := rationalBinomialAmplitude d z τ
  have ht2 : 0 < t^2 := lt_of_le_of_lt (by positivity : 0 ≤ |z|/(2*β)) hlow
  have hden : 0 < 2*β*t^2 := by positivity
  have hu : |rationalBinomialInternal d z τ| ≤ 1 := by
    unfold rationalBinomialInternal
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    have h := (div_lt_iff₀ (by positivity : 0 < 2*β)).1 hlow
    nlinarith only [h]
  have htne : t ≠ 0 := by nlinarith only [ht2]
  have he : 2*t^2*rationalBinomialInternal d z τ = z/β := by
    unfold rationalBinomialInternal
    change 2*t^2*(z/(2*β*t^2)) = z/β
    field_simp [htne]
  have hc : rationalBinomialCheck d z τ = true :=
    decide_eq_true ⟨hβ,ht0,hu,hd,he⟩
  obtain ⟨hN,hNbound,_⟩ := rational_binomial_grid τ hτ
  exact ⟨hc,hN,hNbound⟩

end QuantumAlgorithmResearch.MultivarNorm

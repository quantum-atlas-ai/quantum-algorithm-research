module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialData
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
/-! # Certified rational lower square roots on a finite grid -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- One integer square root yields an explicit rational error enclosure. -/
theorem rational_binomial_sqrt_down (q : ℚ) (N : ℕ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hN : 0 < N) :
    0 ≤ rationalBinomialSqrtDown q N ∧
    rationalBinomialSqrtDown q N ^ 2 ≤ q ∧
    q - rationalBinomialSqrtDown q N ^ 2 < 3 / (N : ℚ) := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  let m : ℕ := ⌊q * (N : ℚ)^2⌋₊
  let k : ℕ := Nat.sqrt m
  have hk0 : (0 : ℚ) ≤ k := by positivity
  have hs : (k : ℚ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have hm : (m : ℚ) ≤ q * (N : ℚ)^2 := Nat.floor_le (by positivity)
  have hs' : (m : ℚ) + 1 ≤ ((k : ℚ) + 1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
  have hf : q * (N : ℚ)^2 < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  have hkN : (k : ℚ) ≤ N := by
    have hb := mul_le_mul_of_nonneg_right hq1 (sq_nonneg (N : ℚ))
    nlinarith only [hs, hm, hb, hk0]
  change 0 ≤ (k : ℚ)/N ∧ ((k : ℚ)/N)^2 ≤ q ∧ q - ((k : ℚ)/N)^2 < 3/N
  refine ⟨div_nonneg hk0 hNq.le, ?_, ?_⟩
  · rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hNq)).2 (hs.trans hm)
  · have he : q < ((k : ℚ)/N)^2 + 3/N := by
      calc
        q < ((k : ℚ)+1)^2 / (N : ℚ)^2 :=
          (lt_div_iff₀ (sq_pos_of_pos hNq)).2 (hf.trans_le hs')
        _ ≤ ((k : ℚ)^2 + 3*N) / (N : ℚ)^2 :=
          div_le_div_of_nonneg_right (by nlinarith only [hkN, hN1]) (sq_nonneg _)
        _ = ((k : ℚ)/N)^2 + 3/N := by field_simp
    linarith only [he]

/-- The chosen denominator is large enough for the relative certificate gap. -/
theorem rational_binomial_grid (τ : ℚ) (hτ : 0 < τ) :
    1 ≤ rationalBinomialGrid τ ∧
    (rationalBinomialGrid τ : ℚ) < 4*(1+τ)/τ + 2 ∧
    3 / (rationalBinomialGrid τ : ℚ) < τ / (1+τ) := by
  have hpos : 0 ≤ 4*(1+τ)/τ := by positivity
  have hlo := Nat.le_ceil (4*(1+τ)/τ)
  have hhi := Nat.ceil_lt_add_one hpos
  have hN : (0 : ℚ) < rationalBinomialGrid τ := by
    unfold rationalBinomialGrid
    positivity
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · unfold rationalBinomialGrid
    push_cast
    linarith only [hhi]
  · apply (div_lt_div_iff₀ hN (by positivity : (0 : ℚ) < 1+τ)).2
    have hl : 4*(1+τ) ≤ (⌈4*(1+τ)/τ⌉₊ : ℚ)*τ := (div_le_iff₀ hτ).1 hlo
    unfold rationalBinomialGrid
    push_cast
    nlinarith only [hl, hτ]

end QuantumAlgorithmResearch.MultivarNorm

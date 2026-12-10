module

public import QuantumAlgorithmResearch.MultivarNorm.WindowData
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic
/-! # A quantitative obstruction for finite windows

These results concern the real-window autocorrelation scheme only. They
do not assert a lower bound for arbitrary joint-oracle quantum circuits.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem window_energy_with_endpoint (n : ℕ) (v : ℕ → ℝ) :
    windowEnergy n v =
      2 * (windowNormSq n v - windowCorrelation n v) + v n ^ 2 := by
  induction n with
  | zero => simp [windowEnergy, windowNormSq, windowCorrelation]
  | succ n ih =>
      simp only [windowEnergy, windowNormSq, windowCorrelation,
        Finset.sum_range_succ] at ih ⊢
      nlinarith

/-- The difference energy is twice the norm/correlation deficit. -/
theorem window_energy_identity (n : ℕ) (v : ℕ → ℝ) (hzero : v n = 0) :
    windowEnergy n v = 2 * (windowNormSq n v - windowCorrelation n v) := by
  simpa [hzero] using window_energy_with_endpoint n v

private def windowIncrement (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0
  | j + 1 => v (j + 1) - v j

private theorem window_increment_sum (k : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), windowIncrement v j) = v k := by
  induction k with
  | zero => simp [windowIncrement]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [windowIncrement]
      ring

private theorem window_increment_sq_sum (k : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), windowIncrement v j ^ 2) =
      v 0 ^ 2 + ∑ j ∈ Finset.range k, (v (j + 1) - v j) ^ 2 := by
  induction k with
  | zero => simp [windowIncrement]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [windowIncrement]
      ring

private theorem window_energy_nonneg (n : ℕ) (v : ℕ → ℝ) :
    0 ≤ windowEnergy n v := by
  unfold windowEnergy
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem window_entry_bound (n k : ℕ) (v : ℕ → ℝ) (hk : k < n) :
    v k ^ 2 ≤ (n : ℝ) * windowEnergy n v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
    (windowIncrement v) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hcs
  rw [window_increment_sum, window_increment_sq_sum] at hcs
  have hprefix : (∑ j ∈ Finset.range k, (v (j + 1) - v j) ^ 2) ≤
      ∑ j ∈ Finset.range n, (v (j + 1) - v j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_of_lt hk)) (fun _ _ _ => sq_nonneg _)
  have henergy : v 0 ^ 2 + (∑ j ∈ Finset.range k,
      (v (j + 1) - v j) ^ 2) ≤ windowEnergy n v := by
    unfold windowEnergy
    linarith
  have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hk
  have hfirst := mul_le_mul_of_nonneg_right henergy
    (show 0 ≤ ((k + 1 : ℕ) : ℝ) by positivity)
  have hsecond := mul_le_mul_of_nonneg_right hkn (window_energy_nonneg n v)
  nlinarith

private theorem window_norm_energy_bound (n : ℕ) (v : ℕ → ℝ) :
    windowNormSq n v ≤ (n : ℝ) ^ 2 * windowEnergy n v := by
  have hsum : (∑ k ∈ Finset.range n, v k ^ 2) ≤
      ∑ _k ∈ Finset.range n, (n : ℝ) * windowEnergy n v :=
    Finset.sum_le_sum fun k hk => window_entry_bound n k v (Finset.mem_range.mp hk)
  simpa [windowNormSq, Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc] using hsum

/-- A unit real window has an inverse-square autocorrelation deficit. -/
theorem window_gap (n : ℕ) (v : ℕ → ℝ) (_hn : 0 < n) (hzero : v n = 0)
    (hunit : windowNormSq n v = 1) :
    1 ≤ 2 * (n : ℝ) ^ 2 * (1 - windowCorrelation n v) := by
  have h := window_norm_energy_bound n v
  rw [window_energy_identity n v hzero, hunit] at h
  nlinarith

/-- An upper margin bound forces the corresponding length/margin inequality. -/
theorem window_margin_length (n : ℕ) (v : ℕ → ℝ) (τ : ℝ) (hn : 0 < n)
    (hzero : v n = 0) (hunit : windowNormSq n v = 1)
    (hmargin : 1 - windowCorrelation n v ≤ τ) :
    1 ≤ 2 * (n : ℝ) ^ 2 * τ := by
  have hgap := window_gap n v hn hzero hunit
  have h := mul_le_mul_of_nonneg_left hmargin
    (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
  exact hgap.trans h

end QuantumAlgorithmResearch.MultivarNorm

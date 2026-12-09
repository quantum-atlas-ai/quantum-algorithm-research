module

public import QuantumAlgorithmResearch.QlsParallelDepth.PeriodicFilter
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

A rate chosen from a finite harmonic sum bounds the actual support and the
slot count uniformly in the promised spectral gap and requested precision.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.FilterParameters

open PeriodicFilter

/-- The actual smoothing radius uses the harmonic sum, without an additional
factor proportional to the number of smoothing stages. -/
theorem radius_eq_harmonic (u J : ℕ) :
    radius u J = (2 / (Real.pi * (u : ℝ))) * (harmonic J : ℝ) := by
  unfold radius harmonic
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold width
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- An instance-independent rate rounded up from the harmonic sum. The
conservative factor also permits computing the rate without evaluating pi. -/
noncomputable def rate (h : ℝ) (J : ℕ) : ℕ := max 1 ⌈2 * (harmonic J : ℝ) / h⌉₊

/-- The rounded rate is positive and gives the required support bound. -/
theorem rate_support (h : ℝ) (hh : 0 < h) (J : ℕ) :
    0 < rate h J ∧ radius (rate h J) J ≤ h / 2 := by
  have hu : 0 < rate h J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu' : (0 : ℝ) < rate h J := by exact_mod_cast hu
  have hceil : 2 * (harmonic J : ℝ) / h ≤ (rate h J : ℝ) :=
    (Nat.le_ceil _).trans (by
      have hn : ⌈2 * (harmonic J : ℝ) / h⌉₊ ≤ rate h J := le_max_right _ _
      exact_mod_cast hn)
  have h1 : 2 * (harmonic J : ℝ) ≤ (rate h J : ℝ) * h := (div_le_iff₀ hh).1 hceil
  refine ⟨hu, ?_⟩
  rw [radius_eq_harmonic, div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos Real.pi_pos hu')).2
  calc
    _ ≤ (rate h J : ℝ) * h := h1
    _ = h / 2 * (2 * (rate h J : ℝ)) := by ring
    _ ≤ h / 2 * (Real.pi * (rate h J : ℝ)) := by gcongr; exact Real.two_le_pi


/-- Rounding adds at most one to the logarithmic harmonic rate bound. -/
theorem rate_le (h : ℝ) (hh : 0 < h) (J : ℕ) :
    (rate h J : ℝ) ≤ 1 + 2 * (1 + Real.log J) / h := by
  have hH : 0 ≤ (harmonic J : ℝ) := by
    unfold harmonic
    push_cast
    exact Finset.sum_nonneg fun j _ => by positivity
  have ha : 0 ≤ 2 * (harmonic J : ℝ) / h := by positivity
  have hb : 2 * (harmonic J : ℝ) / h ≤ 2 * (1 + Real.log J) / h := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (by norm_num)) hh.le
  unfold rate
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · norm_num
    linarith
  · exact (Nat.ceil_lt_add_one ha).le.trans (by linarith)


/-- Four extra smoothing stages reserve half of the final operator error
budget for a precision specified in binary digits. -/
theorem dyadic_truncation_budget (bits : ℕ) {ε η : ℝ}
    (hε : (1 / 2 : ℝ) ^ bits ≤ ε) (hcompile : η ≤ ε / 256) :
    η + (1 / 4 : ℝ) ^ (bits + 4) ≤ ε / 128 := by
  have hp : (1 / 4 : ℝ) ^ bits ≤ (1 / 2 : ℝ) ^ bits :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) bits
  rw [pow_add]
  norm_num
  linarith [mul_le_mul_of_nonneg_right (hp.trans hε) (by norm_num : (0 : ℝ) ≤ 1 / 256)]

end QuantumAlgorithmResearch.QlsParallelDepth.FilterParameters

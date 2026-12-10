module

public import QuantumAlgorithmResearch.NsdeWiener.OccupationNormalization
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict consumer for the final-window inverse occupation bound
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerOccupationNormalizationRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- Ten conditional Gaussian window bounds at each dyadic threshold
suffice for the inverse fourth moment envelope used by normalization. -/
theorem ten_window_inverse_fourth_envelope
    (mass : ℕ → ℕ → ℝ) (hpos : ∀ k, 0 ≤ mass k 10) (hzero : ∀ k, mass k 0 ≤ 1)
    (hstep : ∀ k n, mass k (n + 1) ≤ Real.sqrt ((1 / 2 : ℝ) ^ k) * mass k n) :
    Summable (fun k => 16 * (16 : ℝ) ^ k * mass k 10) ∧
      (∑' k, 16 * (16 : ℝ) ^ k * mass k 10) ≤ 32 := by
  apply inverse_fourth_dyadic_mass_envelope (fun k => mass k 10) hpos
  intro k
  calc
    _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ k) ^ 10 :=
      iterated_window_mass_le_pow (mass k) _ (Real.sqrt_nonneg _) (hzero k) (hstep k) 10
    _ = (Real.sqrt ((1 / 2 : ℝ) ^ k) ^ 2) ^ 5 := by rw [← pow_mul]
    _ = ((1 / 2 : ℝ) ^ k) ^ 5 := by rw [Real.sq_sqrt (by positivity)]
    _ = _ := by rw [← pow_mul, pow_mul']; norm_num

end QuantumAlgorithmResearchTests.NsdeWienerOccupationNormalizationRegression

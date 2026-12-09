import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonGapParameter
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
/-! Full contract locks and concrete consumers of the actual G93 maximum. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonGapParameterRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

-- Independently lock the construction and both complete frozen theorem types.
example (n : ℕ) (k epsilon : ℝ) :
    poissonGapParameter n k epsilon =
      max (2 * epsilon / k) (Real.sqrt (384 / (n : ℝ))) := rfl

example :
    ∀ (n : ℕ), 0 < n → ∀ (k w epsilon : ℝ),
      0 < k → 0 < w → w < 2 * k → 0 < epsilon → epsilon ≤ w / 5 →
      2400 * k ^ 2 / w ^ 2 ≤ (n : ℝ) →
      0 < poissonGapParameter n k epsilon ∧
        poissonGapParameter n k epsilon ≤ 1 ∧
        2 * epsilon ≤ k * poissonGapParameter n k epsilon ∧
        5 * (k * poissonGapParameter n k epsilon) ≤ 2 * w ∧
        384 ≤ (n : ℝ) * (poissonGapParameter n k epsilon) ^ 2 :=
  poisson_gap_parameter_valid

example :
    ∀ (n : ℕ), 0 < n → ∀ (k epsilon : ℝ), 0 < k → 0 < epsilon →
      1 / (poissonGapParameter n k epsilon) ^ 2 =
        min (k ^ 2 / (4 * epsilon ^ 2)) ((n : ℝ) / 384) :=
  poisson_gap_parameter_inverse

-- Both closed max branches admit equality without an extra strict hypothesis.
example (n : ℕ) (k epsilon : ℝ)
    (h : Real.sqrt (384 / (n : ℝ)) ≤ 2 * epsilon / k) :
    poissonGapParameter n k epsilon = 2 * epsilon / k :=
  max_eq_left h

example (n : ℕ) (k epsilon : ℝ)
    (h : 2 * epsilon / k ≤ Real.sqrt (384 / (n : ℝ))) :
    poissonGapParameter n k epsilon = Real.sqrt (384 / (n : ℝ)) :=
  max_eq_right h

private theorem sqrt_at_24576 : Real.sqrt (384 / (24576 : ℝ)) = 1 / 8 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem gap_at_24576 (k epsilon : ℝ) :
    poissonGapParameter 24576 k epsilon = max (2 * epsilon / k) (1 / 8) := by
  simpa only [poissonGapParameter, Nat.cast_ofNat] using
    congrArg (max (2 * epsilon / k)) sqrt_at_24576

-- A strictly precision-dominated branch with noninteger k.
example :
    Real.sqrt (384 / (24576 : ℝ)) < 2 * (1 / 16 : ℝ) / (1 / 2) ∧
      poissonGapParameter 24576 (1 / 2) (1 / 16) = 1 / 4 ∧
      1 / (poissonGapParameter 24576 (1 / 2) (1 / 16)) ^ 2 = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sqrt_at_24576]
    norm_num
  · rw [gap_at_24576]
    norm_num
  · have h := poisson_gap_parameter_inverse 24576 (by norm_num)
      (1 / 2) (1 / 16) (by norm_num) (by norm_num)
    norm_num at h
    simpa only [one_div] using h

-- A strictly finite-sample-dominated branch at the same noninteger scale.
example :
    2 * (1 / 64 : ℝ) / (1 / 2) < Real.sqrt (384 / (24576 : ℝ)) ∧
      poissonGapParameter 24576 (1 / 2) (1 / 64) = 1 / 8 ∧
      1 / (poissonGapParameter 24576 (1 / 2) (1 / 64)) ^ 2 = 64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sqrt_at_24576]
    norm_num
  · rw [gap_at_24576]
    norm_num
  · have h := poisson_gap_parameter_inverse 24576 (by norm_num)
      (1 / 2) (1 / 64) (by norm_num) (by norm_num)
    norm_num at h
    simpa only [one_div] using h

-- The requested tuple lies exactly at equality of the two max arguments.
example :
    2 * (1 / 32 : ℝ) / (1 / 2) = Real.sqrt (384 / (24576 : ℝ)) ∧
      poissonGapParameter 24576 (1 / 2) (1 / 32) = 1 / 8 ∧
      1 / (poissonGapParameter 24576 (1 / 2) (1 / 32)) ^ 2 = 64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sqrt_at_24576]
    norm_num
  · rw [gap_at_24576]
    norm_num
  · have h := poisson_gap_parameter_inverse 24576 (by norm_num)
      (1 / 2) (1 / 32) (by norm_num) (by norm_num)
    norm_num at h
    simpa only [one_div] using h

-- Consume the full admissibility theorem on n=24576, k=w=1/2, epsilon=1/32.
example :
    0 < poissonGapParameter 24576 (1 / 2) (1 / 32) ∧
      poissonGapParameter 24576 (1 / 2) (1 / 32) ≤ 1 ∧
      2 * (1 / 32 : ℝ) ≤ (1 / 2) * poissonGapParameter 24576 (1 / 2) (1 / 32) ∧
      5 * ((1 / 2) * poissonGapParameter 24576 (1 / 2) (1 / 32)) ≤ 2 * (1 / 2) ∧
      384 ≤ (24576 : ℝ) * (poissonGapParameter 24576 (1 / 2) (1 / 32)) ^ 2 :=
  poisson_gap_parameter_valid 24576 (by norm_num) (1 / 2) (1 / 2) (1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Both epsilon ≤ w/5 and the large-n assumption include their equality boundary.
example :
    0 < poissonGapParameter 2400 (1 / 2) (1 / 10) ∧
      poissonGapParameter 2400 (1 / 2) (1 / 10) ≤ 1 ∧
      2 * (1 / 10 : ℝ) ≤ (1 / 2) * poissonGapParameter 2400 (1 / 2) (1 / 10) ∧
      5 * ((1 / 2) * poissonGapParameter 2400 (1 / 2) (1 / 10)) ≤ 2 * (1 / 2) ∧
      384 ≤ (2400 : ℝ) * (poissonGapParameter 2400 (1 / 2) (1 / 10)) ^ 2 :=
  poisson_gap_parameter_valid 2400 (by norm_num) (1 / 2) (1 / 2) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The inverse identity also applies at a sample size outside the validity domain.
example : 1 / (poissonGapParameter 96 (1 / 2) (1 / 32)) ^ 2 = 1 / 4 := by
  have h := poisson_gap_parameter_inverse 96 (by norm_num)
    (1 / 2) (1 / 32) (by norm_num) (by norm_num)
  norm_num at h
  simpa only [one_div] using h

#print axioms poisson_gap_parameter_valid
#print axioms poisson_gap_parameter_inverse

end Qatlib.Tests.PoissonGapParameterRegression

import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs
/-!
Independent literal scalar contract and boundary consumers. These tests do
not certify the unformalized arbitrary-CP/TNI normal-form or matrix bridge.
-/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterFiniteMultiplicityRegression

open QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- Independent expansion, including the full perpendicular high-space mass. -/
def literalError (m : ℕ) (C e b n c w : ℝ) : ℝ :=
  max (((m : ℝ) - 1) * (e * w + n * (1 - w)))
    ((((m : ℝ) - 1) * (e * w + n * (1 - w)) +
      Real.sqrt ((2 * ((C - 1) * w * (1 - w) - (m : ℝ) * e * w +
        b * (1 - w)) + ((m : ℝ) - 1) * (e * w + n * (1 - w))) ^ 2 +
        4 * ((c - (1 + (C - 1) * w)) ^ 2 * w * (1 - w)))) / 2) /
    (1 + (C - 1) * w)

/-- One choice must work at all target weights, not a weight-dependent choice. -/
def FullResult (m : ℕ) (C e b n c : ℝ) : Prop :=
  ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
    c ^ 2 ≤ C - (m : ℝ) * e' ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      literalError m C e' 0 0 c w ≤ literalError m C e b n c w

-- Complete literal expected type: no covariance/root/error certificate input,
-- no upper C bound, nonnegative coherence, or m≥2 restriction is admitted.
example (m : ℕ) (hm : 1 ≤ m) (C e b n c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        literalError m C e' 0 0 c w ≤ literalError m C e b n c w := by
  simpa only [literalError, err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R] using
    finite_elimination m hm C e b n c hC he hb hn ha hd hc

private theorem invoke_full (m : ℕ) (hm : 1 ≤ m) (C e b n c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)) :
    FullResult m C e b n c := by
  simpa only [FullResult, literalError, err, Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator, Q, L, R] using
    finite_elimination m hm C e b n c hC he hb hn ha hd hc

-- m=1 retains arbitrary n in the scalar model, rather than assuming n=0.
example (C e b n c w : ℝ) :
    literalError 1 C e b n c w = literalError 1 C e b 0 c w := by
  simp only [literalError, Nat.cast_one, sub_self, zero_mul, add_zero]

example : FullResult 1 2 (1/4) (1/4) 7 (-1/2) := by
  apply invoke_full <;> norm_num

-- C=1, with both leakages positive, cannot use division by C−1.
example : FullResult 2 1 (1/6) (1/4) 0 (-1/2) := by
  apply invoke_full <;> norm_num

-- b=0 and e=0 branches, including negative saturated coherence.
example : FullResult 2 2 (1/2) 0 0 (-1) := by
  apply invoke_full <;> norm_num

example : FullResult 2 2 0 (1/2) 0 (-1) := by
  apply invoke_full <;> norm_num

example : FullResult 1 1 0 0 0 1 := by
  apply invoke_full <;> norm_num

-- Both leakages, high depolarization, negative coherence, CP equality.
example : FullResult 2 2 (1/4) (1/4) (1/4) (-3/4) := by
  apply invoke_full <;> norm_num

-- Either Choi factor may vanish; strict CP inequalities are not required.
example : FullResult 2 2 1 0 0 0 := by
  apply invoke_full <;> norm_num

example : FullResult 2 2 (1/4) 1 0 0 := by
  apply invoke_full <;> norm_num

-- Literal spectral endpoint errors detect loss of the perpendicular block.
example : literalError 2 2 (1/4) (1/4) (1/4) (-3/4) 0 = 1/2 := by
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [literalError, Real.sqrt_div, h9, h16]

example : literalError 2 2 (1/4) (1/4) (1/4) (-3/4) 1 = 1/4 := by
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [literalError, Real.sqrt_div, h9, h16]

-- Zero radicand contribution needs no sign restriction on the low error.
example : Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator (-1) 0 0 ≤ Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator (-1) 1 0 := by
  exact errorNumerator_mono_mass (-1) 0 1 0 (by norm_num) (by norm_num)

example : |2 * (-1 : ℝ) + 1| < |2 * (-1 : ℝ) + 0| := by norm_num

-- The same witness is consumed simultaneously at three weights and on all
-- weights. This must not be replaced by three independently chosen witnesses.
example : ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ (1/4 : ℝ) ∧
    (∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      literalError 2 2 e' 0 0 (-3/4) w ≤
        literalError 2 2 (1/4) (1/4) (1/4) (-3/4) w) ∧
    literalError 2 2 e' 0 0 (-3/4) 0 ≤
      literalError 2 2 (1/4) (1/4) (1/4) (-3/4) 0 ∧
    literalError 2 2 e' 0 0 (-3/4) (1/2) ≤
      literalError 2 2 (1/4) (1/4) (1/4) (-3/4) (1/2) ∧
    literalError 2 2 e' 0 0 (-3/4) 1 ≤
      literalError 2 2 (1/4) (1/4) (1/4) (-3/4) 1 := by
  have h : FullResult 2 2 (1/4) (1/4) (1/4) (-3/4) := by
    apply invoke_full <;> norm_num
  rcases h with ⟨e', h0, he, _, _, hall⟩
  exact ⟨e', h0, he, hall, hall 0 (by norm_num) (by norm_num),
    hall (1/2) (by norm_num) (by norm_num), hall 1 (by norm_num) (by norm_num)⟩

end Qatlib.Tests.TrotterFiniteMultiplicityRegression

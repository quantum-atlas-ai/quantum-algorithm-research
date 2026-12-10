module

public import QuantumAlgorithmResearch.NsdeWiener.LongTimeOracleObstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the calibrated Wiener ramp
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerLongTimeOracleObstructionRegression

open QuantumAlgorithmResearch.NsdeWiener
open Qatlib.Concepts.QueryComplexity.PrepQueries

/-- The unit-width terminal exponent band in the Wiener ramp argument
gives an inverse-root time amplitude with a constant feedback loss. -/
theorem calibrated_ramp_amplitude
    (x S : ℝ → ℝ) (T a m : ℝ) (hT : 0 ≤ T) (hm : 0 ≤ m) (hmass : T * m ^ 2 = 1)
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hpeak : ∀ t ∈ Set.Icc 0 T, S t ≤ S T)
    (hband : a ≤ S T ∧ S T ≤ a + 1)
    (htrajectory : ∀ t ∈ Set.Icc 0 T, |x t| = (m * Real.exp (-a)) * Real.exp
      (S t - (∫ u in 0..t, (1 - Real.exp (-(t - u))) * x u ^ 2))) :
    m * Real.exp (-(Real.exp 1 ^ 2)) ≤ |x T| := by
  have hcal : (m * Real.exp (-a)) * Real.exp (S T) = m * Real.exp (S T - a) := by
    rw [mul_assoc, ← Real.exp_add, show -a + S T = S T - a by ring]
  have hlo : m ≤ (m * Real.exp (-a)) * Real.exp (S T) := by
    rw [hcal]
    calc
      _ = m * Real.exp 0 := by rw [Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_nonneg.mpr hband.1)) hm
  have hhi : (m * Real.exp (-a)) * Real.exp (S T) ≤ m * Real.exp 1 := by
    rw [hcal]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hband.2])) hm
  have hscale : T * (m * Real.exp 1) ^ 2 = Real.exp 1 ^ 2 := by
    rw [mul_pow, ← mul_assoc, hmass, one_mul]
  have h := terminal_volterra_amplitude_lower x S T (m * Real.exp (-a)) m (m * Real.exp 1)
    hT (mul_nonneg hm (Real.exp_pos _).le) hx hpeak hlo hhi htrajectory
  rwa [hscale] at h

/-- The damped ramp input scale bounds every query slot, including
the slots for inverse and controlled calls once they satisfy the same gap. -/
theorem calibrated_ramp_query_budget
    {J : Type*} [Fintype J] [DecidableEq J]
    (U Q R : ℕ → EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)
    (hU : ∀ i z, ‖U i z‖ = ‖z‖) (hQ : ∀ i z, ‖Q i z‖ = ‖z‖)
    (hR : ∀ i z, ‖R i z‖ = ‖z‖)
    (A T m : ℝ) (hm : m ≤ 1)
    (hgap : ∀ i, ‖Q i - R i‖ ≤ 2 * m * Real.exp (T - A))
    (q : ℕ) (z : EuclideanSpace ℂ J) (hz : ‖z‖ = 1)
    (event : Finset J) (hyes : 2 / 3 ≤ born event (queryRun U Q q z))
    (hno : born event (queryRun U R q z) ≤ 1 / 3) :
    Real.exp (A - T) / 12 ≤ (q : ℝ) := by
  refine terminal_sign_exponential_query_lower U Q R hU hQ hR (A - T) ?_ q z hz event hyes hno
  intro i
  calc
    _ ≤ (2 * m) * Real.exp (T - A) := hgap i
    _ ≤ 2 * Real.exp (T - A) :=
      mul_le_mul_of_nonneg_right (by linarith only [hm]) (Real.exp_pos _).le
    _ = _ := by rw [show T - A = -(A - T) by ring]

end QuantumAlgorithmResearchTests.NsdeWienerLongTimeOracleObstructionRegression

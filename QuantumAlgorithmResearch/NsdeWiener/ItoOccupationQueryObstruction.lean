module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# A quadratic occupation lower bound from an integrated energy budget

The fourth-moment feedback can absorb only a controlled fraction of the
energy when the sixth moment is bounded. The remaining energy forces a
positive occupation of the noisy coordinate.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory

/-- A sixth-moment budget and an integrated energy floor force a lower
bound on the second moment of the noisy coordinate. The fourth moment
accounts for the energy stored in the deterministic feedback coordinate. -/
public theorem ito_occupation_lower_from_energy
    (v : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hv : ContinuousOn v (Set.Icc 0 T))
    (hSix : (∫ t in 0..T, v t ^ 6) ≤ 1024 * T)
    (hEnergy : T / 4 ≤
      (∫ t in 0..T, v t ^ 2) + (∫ t in 0..T, v t ^ 4) + T / 32) :
    T / 1048576 ≤ ∫ t in 0..T, v t ^ 2 := by
  have hSixInt : IntervalIntegrable (fun t => v t ^ 6) volume 0 T :=
    (hv.pow 6).intervalIntegrable_of_Icc hT.le
  have hScaledTwo : ContinuousOn
      (fun t => ((32768 : ℝ) ^ 2) * v t ^ 2) (Set.Icc 0 T) :=
    continuousOn_const.mul (hv.pow 2)
  have hScaledFour : ContinuousOn (fun t => (65536 : ℝ) * v t ^ 4) (Set.Icc 0 T) :=
    continuousOn_const.mul (hv.pow 4)
  have hIntegrated :
      (∫ t in 0..T, (65536 : ℝ) * v t ^ 4) ≤
        (∫ t in 0..T, v t ^ 6 + ((32768 : ℝ) ^ 2) * v t ^ 2) := by
    apply intervalIntegral.integral_mono_on hT.le
      (hScaledFour.intervalIntegrable_of_Icc hT.le)
      (((hv.pow 6).add hScaledTwo).intervalIntegrable_of_Icc hT.le)
    intro t _
    have hSquare : 0 ≤ v t ^ 2 * (v t ^ 2 - 32768) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hExpand : v t ^ 2 * (v t ^ 2 - 32768) ^ 2 =
        v t ^ 6 + ((32768 : ℝ) ^ 2) * v t ^ 2 - (65536 : ℝ) * v t ^ 4 := by
      ring
    rw [hExpand] at hSquare
    exact sub_nonneg.mp hSquare
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hSixInt
    (hScaledTwo.intervalIntegrable_of_Icc hT.le), intervalIntegral.integral_const_mul]
    at hIntegrated
  norm_num at hIntegrated
  have hFour : (∫ t in 0..T, v t ^ 4) ≤
      T / 64 + 16384 * (∫ t in 0..T, v t ^ 2) := by
    linarith only [hIntegrated, hSix]
  linarith only [hFour, hEnergy, hT]

end QuantumAlgorithmResearch.NsdeWiener

module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Integrated stability of additive Itô restarts

The quadratic Lyapunov drift absorbs the one-sided expansion rate.
On a resolved grid, the error propagation uses each integrated rate
before taking a common bound for all time intervals.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory
open scoped BigOperators

/-- A quadratic Lyapunov drift absorbs a linear radial expansion term
under the small-excitation condition, leaving a margin of half the damping. -/
public theorem ito_exponential_drift_margin
    (a theta beta r : ℝ) (ha : 0 < a) (hTheta : 0 < theta)
    (hBeta : beta ^ 2 ≤ theta * a ^ 2) :
    (a / 4 - theta * a * r ^ 2) + (-a + beta * r + a / 2) ≤ 0 := by
  have hscale : 0 < 4 * theta * a := mul_pos (mul_pos (by norm_num) hTheta) ha
  have hdiff : 0 ≤ theta * a ^ 2 - beta ^ 2 := sub_nonneg.mpr hBeta
  have hscaled : 0 ≤ (4 * theta * a) * (a / 4 - beta * r + theta * a * r ^ 2) := by
    calc
      _ ≤ (2 * theta * a * r - beta) ^ 2 + (theta * a ^ 2 - beta ^ 2) :=
        add_nonneg (sq_nonneg _) hdiff
      _ = _ := by ring
  have hYoung : 0 ≤ a / 4 - beta * r + theta * a * r ^ 2 :=
    (mul_nonneg_iff_of_pos_left hscale).mp hscaled
  linarith only [hYoung]

/-- After additive restart defects, the exact products of the local
exponential propagators combine into a single integrated rate for each
defect. A uniform envelope can therefore be applied once per remaining
time interval. -/
public theorem restart_integrated_kernel_bound
    (grid err defect : ℕ → ℝ) (rate : ℝ → ℝ)
    (hIntegrable : ∀ j, IntervalIntegrable rate volume (grid j) (grid (j + 1)))
    (hStep : ∀ j, err (j + 1) ≤
      Real.exp (∫ t in grid j..grid (j + 1), rate t) * err j + defect j)
    (m : ℕ) :
    err m ≤ err 0 * Real.exp (∫ t in grid 0..grid m, rate t) +
      ∑ j ∈ Finset.Ico 0 m, defect j * Real.exp (∫ t in grid (j + 1)..grid m, rate t) := by
  let coeff (j : ℕ) := Real.exp (∫ t in grid j..grid (j + 1), rate t)
  have hProduct (k : ℕ) (hk : k ≤ m) :
      (∏ j ∈ Finset.Ico k m, coeff j) =
        Real.exp (∫ t in grid k..grid m, rate t) := by
    change (∏ j ∈ Finset.Ico k m, Real.exp (∫ t in grid j..grid (j + 1), rate t)) = _
    rw [← Real.exp_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := grid) hk (fun j _ => hIntegrable j)]
  have hRec := discrete_gronwall_prod_general (u := err) (b := defect) (c := coeff)
    (n₀ := 0) (n := m) (fun j _ => hStep j) (fun j _ => (Real.exp_pos _).le) (Nat.zero_le m)
  rw [hProduct 0 (Nat.zero_le m)] at hRec
  calc
    err m ≤ err 0 * Real.exp (∫ t in grid 0..grid m, rate t) +
        ∑ j ∈ Finset.Ico 0 m, defect j * ∏ i ∈ Finset.Ico (j + 1) m, coeff i := hRec
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hProduct (j + 1) (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)]

end QuantumAlgorithmResearch.NsdeWiener

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Qatlib.Concepts.QueryComplexity.PrepQueries.NativeQueries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Terminal amplification and the preparation-query budget

The feedback kernel bounds the loss from the reference growth on a selected
path. A separate preparation-query bound converts a small oracle separation
into an exponential query requirement for a sign-sensitive terminal estimate.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory

/-- A peak of the reference exponent at the terminal time controls the entire
quadratic feedback integral and gives a lower bound for the terminal amplitude. -/
public theorem terminal_volterra_amplitude_lower
    (x S : ℝ → ℝ) (T eta lo hi : ℝ) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hpeak : ∀ t ∈ Set.Icc 0 T, S t ≤ S T)
    (hlo : lo ≤ eta * Real.exp (S T)) (hhi : eta * Real.exp (S T) ≤ hi)
    (htrajectory : ∀ t ∈ Set.Icc 0 T, |x t| = eta * Real.exp
      (S t - (∫ u in 0..t, (1 - Real.exp (-(t - u))) * x u ^ 2))) :
    lo * Real.exp (-(T * hi ^ 2)) ≤ |x T| := by
  let K (t u : ℝ) : ℝ := (1 - Real.exp (-(t - u))) * x u ^ 2
  let D (t : ℝ) : ℝ := ∫ u in 0..t, K t u
  change ∀ t ∈ Set.Icc 0 T, |x t| = eta * Real.exp (S t - D t) at htrajectory
  have hK_nonneg (t u : ℝ) (hu : u ≤ t) : 0 ≤ K t u := by
    have he : Real.exp (-(t - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (sub_nonneg.mpr he) (sq_nonneg _)
  have hD_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ D t :=
    intervalIntegral.integral_nonneg ht (fun u hu => hK_nonneg t u hu.2)
  have hcap (t : ℝ) (ht : t ∈ Set.Icc 0 T) : |x t| ≤ hi := by
    rw [htrajectory t ht]
    have hre : S t - D t ≤ S T :=
      (sub_le_self _ (hD_nonneg t ht.1)).trans (hpeak t ht)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) heta).trans hhi
  have hhi0 : 0 ≤ hi := (mul_nonneg heta (Real.exp_pos _).le).trans hhi
  have hK_cont : ContinuousOn (K T) (Set.Icc 0 T) := by
    have he : Continuous (fun u : ℝ => Real.exp (-(T - u))) :=
      ((continuous_const.sub continuous_id).neg).rexp
    exact (continuous_const.sub he).continuousOn.mul (hx.pow 2)
  have hD_bound : D T ≤ T * hi ^ 2 := by
    change (∫ u in 0..T, K T u) ≤ T * hi ^ 2
    calc
      _ ≤ ∫ _ in 0..T, hi ^ 2 := by
        apply intervalIntegral.integral_mono_on hT
          (hK_cont.intervalIntegrable_of_Icc hT) (intervalIntegrable_const)
        intro u hu
        have hsq : x u ^ 2 ≤ hi ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hhi0]
          exact hcap u hu)
        have hk : 1 - Real.exp (-(T - u)) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
        change (1 - Real.exp (-(T - u))) * x u ^ 2 ≤ hi ^ 2
        calc
          _ ≤ 1 * x u ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
          _ = x u ^ 2 := one_mul _
          _ ≤ _ := hsq
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have htT : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  calc
    _ ≤ eta * Real.exp (S T) * Real.exp (-(T * hi ^ 2)) :=
      mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
    _ ≤ eta * Real.exp (S T) * Real.exp (-(D T)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hD_bound))
        (mul_nonneg heta (Real.exp_pos _).le)
    _ = |x T| := by
      rw [htrajectory T htT, sub_eq_add_neg, Real.exp_add, mul_assoc]

open Qatlib.Concepts.QueryComplexity.PrepQueries

/-- A constant Born probability separation with query distance bounded by
twice the inverse exponential of the gain requires exponentially many
queries. The interleavings and the queried maps can vary with the slot. -/
public theorem terminal_sign_exponential_query_lower
    {J : Type*} [Fintype J] [DecidableEq J]
    (U Q R : ℕ → EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)
    (hU : ∀ i z, ‖U i z‖ = ‖z‖) (hQ : ∀ i z, ‖Q i z‖ = ‖z‖)
    (hR : ∀ i z, ‖R i z‖ = ‖z‖)
    (gain : ℝ) (hgap : ∀ i, ‖Q i - R i‖ ≤ 2 * Real.exp (-gain))
    (q : ℕ) (z : EuclideanSpace ℂ J) (hz : ‖z‖ = 1)
    (event : Finset J) (hyes : 2 / 3 ≤ born event (queryRun U Q q z))
    (hno : born event (queryRun U R q z) ≤ 1 / 3) :
    Real.exp gain / 12 ≤ (q : ℝ) := by
  have hy := (queryRun_norm U Q hU hQ q z).trans hz
  have hn := (queryRun_norm U R hU hR q z).trans hz
  have hp := born_difference event (queryRun U Q q z) (queryRun U R q z) hy hn
  have hd := queryRun_distance U Q R hU hQ hR (2 * Real.exp (-gain)) hgap q z
  rw [hz, mul_one] at hd
  have hsep : (1 : ℝ) / 3 ≤ born event (queryRun U Q q z) - born event (queryRun U R q z) :=
    by linarith only [hyes, hno]
  have hq : (1 : ℝ) / 3 ≤ 4 * (q : ℝ) * Real.exp (-gain) := by
    calc
      _ ≤ |born event (queryRun U Q q z) - born event (queryRun U R q z)| :=
        hsep.trans (le_abs_self _)
      _ ≤ 2 * ‖queryRun U Q q z - queryRun U R q z‖ := hp
      _ ≤ 2 * ((q : ℝ) * (2 * Real.exp (-gain))) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring
  have hscaled : (1 / 3 : ℝ) * Real.exp gain ≤ 4 * (q : ℝ) := by
    calc
      _ ≤ (4 * (q : ℝ) * Real.exp (-gain)) * Real.exp gain :=
        mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith only [hscaled]

end QuantumAlgorithmResearch.NsdeWiener

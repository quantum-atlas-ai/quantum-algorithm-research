import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.DyadicSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-!
# The fixed worst-query Ramsey budget, with no logarithmic factor

Ceilings and both readout axes are counted. The actual logarithmic shot
schedule is bounded by an explicit affine envelope before summing its cost.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

noncomputable def ramseyShotCount (L j : ℕ) : ℕ :=
  Nat.ceil (512 * Real.log (96 * (2 : ℝ) ^ (L + 1 - j)))
noncomputable def ramseyFinalLevel (ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (Real.pi / (8 * ε)))

private theorem shot_envelope (L j : ℕ) :
    ramseyShotCount L j ≤ 2357 + 359 * (L + 1 - j) := by
  have h2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 < (11 / 10 : ℝ) := by linarith [Real.log_three_lt_d9]
  have h96 : Real.log 96 < (46 / 10 : ℝ) := by
    have he : Real.log 96 = Real.log 3 + 5 * Real.log 2 := by
      rw [show (96 : ℝ) = 3 * 2 ^ 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    rw [he]
    linarith
  unfold ramseyShotCount
  apply Nat.ceil_le.mpr
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hk : 0 ≤ ((L + 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left h2.le hk
  nlinarith

/-- The final actual dyadic power is less than twice the requested resolution. -/
theorem ramsey_final_power_upper (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (2 : ℝ) ^ ramseyFinalLevel ε < Real.pi / (4 * ε) := by
  have hx : 0 < Real.pi / (8 * ε) := by positivity
  have hx1 : 1 ≤ Real.pi / (8 * ε) := by
    apply (le_div_iff₀ (by positivity : 0 < 8 * ε)).mpr
    nlinarith [Real.pi_gt_three]
  have hl : 0 ≤ Real.logb 2 (Real.pi / (8 * ε)) :=
    Real.logb_nonneg (by norm_num) hx1
  have hc := Nat.ceil_lt_add_one hl
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hc
  rw [Real.rpow_natCast, Real.rpow_add_one (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hx] at hr
  change (2 : ℝ) ^ ramseyFinalLevel ε < _ at hr
  convert hr using 1 <;> ring

/-- The final dyadic scale really resolves the prescribed angle precision. -/
theorem ramsey_final_power_lower (ε : ℝ) (hε0 : 0 < ε) :
    Real.pi / (8 * ε) ≤ (2 : ℝ) ^ ramseyFinalLevel ε := by
  have hx : 0 < Real.pi / (8 * ε) := by positivity
  have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.le_ceil (Real.logb 2 (Real.pi / (8 * ε))))
  rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hx] at hr

/-- Literal ceiling/log schedule, all powers and both axes: fewer than 40000/ε queries. -/
theorem ramsey_fine_query_count (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (dyadicQueryCount (ramseyFinalLevel ε)
      (ramseyShotCount (ramseyFinalLevel ε)) : ℝ) < 40000 / ε := by
  let L := ramseyFinalLevel ε
  have hnat := dyadic_query_count_bound L 2357 359 (ramseyShotCount L)
    (fun j _ => shot_envelope L j)
  have hreal : (dyadicQueryCount L (ramseyShotCount L) : ℝ) ≤ 49200 * (2 : ℝ) ^ L := by
    exact_mod_cast (by nlinarith [hnat] : dyadicQueryCount L (ramseyShotCount L) ≤ 49200 * 2 ^ L)
  have hpower : (2 : ℝ) ^ L < Real.pi / (4 * ε) := ramsey_final_power_upper ε hε0 hε1
  calc
    _ ≤ 49200 * (2 : ℝ) ^ L := hreal
    _ < 49200 * (Real.pi / (4 * ε)) := mul_lt_mul_of_pos_left hpower (by norm_num)
    _ < 40000 / ε := by
      apply (lt_div_iff₀ hε0).mpr
      have he : 49200 * (Real.pi / (4 * ε)) * ε = 12300 * Real.pi := by
        field_simp
        <;> ring
      rw [he]
      nlinarith [Real.pi_lt_d2]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators

/-- Per-axis failure allocation for the unchanged literal shot schedule. -/
noncomputable def ramseyStageFailure (L j : ℕ) : ℝ := 1 / (48 * (2 : ℝ)^(L + 1 - j))

theorem ramsey_stage_failure_pos (L j : ℕ) : 0 < ramseyStageFailure L j := by
  unfold ramseyStageFailure
  positivity

theorem ramsey_stage_failure_lt_one (L j : ℕ) : ramseyStageFailure L j < 1 := by
  have hp : 1 ≤ (2 : ℝ)^(L + 1 - j) := one_le_pow₀ (by norm_num)
  unfold ramseyStageFailure
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

theorem ramsey_shot_count_pos (L j : ℕ) : 0 < ramseyShotCount L j := by
  have hp : 1 ≤ (2 : ℝ)^(L + 1 - j) := one_le_pow₀ (by norm_num)
  have hl : 0 < Real.log (96 * (2 : ℝ)^(L + 1 - j)) := Real.log_pos (by nlinarith)
  have hc := Nat.le_ceil (512 * Real.log (96 * (2 : ℝ)^(L + 1 - j)))
  change 0 < Nat.ceil (512 * Real.log (96 * (2 : ℝ)^(L + 1 - j)))
  by_contra hn
  have hz : Nat.ceil (512 * Real.log (96 * (2 : ℝ)^(L + 1 - j))) = 0 := by omega
  rw [hz] at hc
  norm_num at hc
  linarith

/-- Literal ceilings give a probability-coordinate radius of 1/32, hence signed radius 1/16. -/
theorem ramsey_shot_radius (L j : ℕ) :
    Real.sqrt (Real.log (2 / ramseyStageFailure L j) / (2 * (ramseyShotCount L j : ℝ))) ≤ 1 / 32 := by
  have hc := Nat.le_ceil (512 * Real.log (96 * (2 : ℝ)^(L + 1 - j)))
  have hr : 0 < (ramseyShotCount L j : ℝ) := Nat.cast_pos.mpr (ramsey_shot_count_pos L j)
  have he : 2 / ramseyStageFailure L j = 96 * (2 : ℝ)^(L + 1 - j) := by
    unfold ramseyStageFailure
    field_simp
    ring
  rw [he]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2 * (ramseyShotCount L j : ℝ))).mpr
  change 512 * Real.log (96 * (2 : ℝ)^(L + 1 - j)) ≤ (ramseyShotCount L j : ℝ) at hc
  nlinarith

/-- One axis uses at most 1/48 total failure mass over all dyadic levels. -/
theorem ramsey_stage_failure_sum (L : ℕ) :
    (∑ j : Fin (L + 1), ramseyStageFailure L j) ≤ 1 / 48 := by
  have he (j : Fin (L + 1)) :
      ramseyStageFailure L j = (2 : ℝ)^j.val / (48 * (2 : ℝ)^(L + 1)) := by
    have hp : (2 : ℝ)^(L + 1 - j.val) * (2 : ℝ)^j.val = (2 : ℝ)^(L + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ L + 1)]
    unfold ramseyStageFailure
    field_simp
    nlinarith [hp]
  simp_rw [he]
  rw [← Finset.sum_div]
  have hg : (∑ j : Fin (L + 1), (2 : ℝ)^j.val) + 1 = (2 : ℝ)^(L + 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact_mod_cast dyadic_geometric_sum L
  apply (div_le_iff₀ (by positivity : 0 < 48 * (2 : ℝ)^(L + 1))).mpr
  nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

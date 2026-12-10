module

public import QuantumAlgorithmResearch.NsdeWiener.CoherentPathOutputError

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers of finite coherent path error
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCoherentPathOutputErrorRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Reversing the phase on a single label of mass delta saturates the
four-times-bad-mass bound without changing its physical ray. -/
theorem rare_label_phase_flip_saturates
    (delta : ℝ) (hd₀ : 0 ≤ delta) (hd₁ : delta ≤ 1) :
    (∑ i : Fin 2, (if i = 0 then 1 - delta else delta) *
        ‖(if i = 0 then (1 : ℝ) else -1) - 1‖ ^ 2) = 4 * delta := by
  let w (i : Fin 2) : ℝ := if i = 0 then 1 - delta else delta
  let actual (i : Fin 2) : ℝ := if i = 0 then 1 else -1
  let target (_ : Fin 2) : ℝ := 1
  let good : Finset (Fin 2) := {0}
  have hw (i : Fin 2) : 0 ≤ w i := by
    by_cases hi : i = 0
    · simpa only [w, ite_eq_left hi] using sub_nonneg.mpr hd₁
    · simpa only [w, ite_eq_right hi] using hd₀
  have hMass : ∑ i, w i = 1 := by
    norm_num [w, Fin.sum_univ_two]
  have ha (i : Fin 2) : ‖actual i‖ ≤ 1 := by
    by_cases hi : i = 0 <;> norm_num [actual, hi, Real.norm_eq_abs]
  have ht (i : Fin 2) : ‖target i‖ ≤ 1 := by norm_num [target, Real.norm_eq_abs]
  have hg (i : Fin 2) (hi : i ∈ good) : ‖actual i - target i‖ ≤ 0 := by
    have hzero : i = 0 := Finset.mem_singleton.mp hi
    norm_num [actual, target, hzero, Real.norm_eq_abs]
  have hb : (∑ i, if i ∈ good then 0 else w i) ≤ delta := by
    norm_num [good, w, Fin.sum_univ_two]
  change (∑ i, w i * ‖actual i - target i‖ ^ 2) = 4 * delta
  apply le_antisymm
  · simpa using coherent_path_squared_error_le w good actual target 0 delta hw hMass ha ht hg hb
  · norm_num [w, actual, target, Fin.sum_univ_two, Real.norm_eq_abs]
    linarith only []

/-- Moving mass delta from a deterministic label to a new label gives
a squared amplitude error bounded by twice delta. -/
theorem new_label_amplitude_budget
    (delta : ℝ) (hd₀ : 0 ≤ delta) (hd₁ : delta ≤ 1) :
    (1 - Real.sqrt (1 - delta)) ^ 2 + delta ≤ 2 * delta := by
  let p (i : Fin 2) : ℝ := if i = 0 then 1 else 0
  let q (i : Fin 2) : ℝ := if i = 0 then 1 - delta else delta
  have hp (i : Fin 2) : 0 ≤ p i := by
    by_cases hi : i = 0 <;> norm_num [p, hi]
  have hq (i : Fin 2) : 0 ≤ q i := by
    by_cases hi : i = 0
    · simpa only [q, ite_eq_left hi] using sub_nonneg.mpr hd₁
    · simpa only [q, ite_eq_right hi] using hd₀
  calc
    _ = ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
      norm_num [p, q, Fin.sum_univ_two, Real.sq_sqrt hd₀]
    _ ≤ ∑ i, |p i - q i| := coherent_path_probability_error_le p q hp hq
    _ = _ := by
      have hsub : (1 : ℝ) - (1 - delta) = delta := by ring
      norm_num [p, q, Fin.sum_univ_two, hsub, abs_of_nonneg hd₀]
      ring

/-- A two-word conditional tilt changes the bad marginal from one
quarter to one third. A phase flip on that marginal reaches the
squared coherent error bound. -/
theorem conditional_tilt_phase_flip_bound :
    (∑ i : Fin 2, ((if i = 0 then (3 / 4 : ℝ) else 1 / 4) *
        (if i = 0 then ((1 + 3) / 2 : ℝ) else (2 + 4) / 2) / (9 / 4)) *
        ‖(if i = 0 then (1 : ℝ) else -1) - 1‖ ^ 2) ≤ 4 / 3 := by
  let p (i : Fin 2) : ℝ := if i = 0 then 3 / 4 else 1 / 4
  let gain (i : Fin 2) : ℝ := if i = 0 then (1 + 3) / 2 else (2 + 4) / 2
  let actual (i : Fin 2) : ℝ := if i = 0 then 1 else -1
  let target (_ : Fin 2) : ℝ := 1
  let good : Finset (Fin 2) := {0}
  have hp (i : Fin 2) : 0 ≤ p i := by
    by_cases hi : i = 0 <;> norm_num [p, hi]
  have hGain (i : Fin 2) : 0 ≤ gain i := by
    by_cases hi : i = 0 <;> norm_num [gain, hi]
  have hCap (i : Fin 2) : gain i ≤ 3 := by
    by_cases hi : i = 0 <;> norm_num [gain, hi]
  have hMass : ∑ i, p i * gain i = 9 / 4 := by
    norm_num [p, gain, Fin.sum_univ_two]
  have hActual (i : Fin 2) : ‖actual i‖ ≤ 1 := by
    by_cases hi : i = 0 <;> norm_num [actual, hi, Real.norm_eq_abs]
  have hTarget (i : Fin 2) : ‖target i‖ ≤ 1 := by norm_num [target, Real.norm_eq_abs]
  have hGood (i : Fin 2) (hi : i ∈ good) : ‖actual i - target i‖ ≤ 0 := by
    have hzero : i = 0 := Finset.mem_singleton.mp hi
    norm_num [actual, target, hzero]
  have hBad : (∑ i, if i ∈ good then 0 else p i) ≤ 1 / 4 := by
    norm_num [p, good, Fin.sum_univ_two]
  have h := coherent_tilted_guard_squared_error_le p gain good actual target
    (9 / 4) 3 0 (1 / 4) hp hGain hCap (by norm_num) hMass (by norm_num)
    hActual hTarget hGood hBad
  rw [show (0 : ℝ) ^ 2 + 4 * ((1 / 4) * 3 / (9 / 4)) = 4 / 3 by norm_num] at h
  exact h

end QuantumAlgorithmResearchTests.NsdeWienerCoherentPathOutputErrorRegression

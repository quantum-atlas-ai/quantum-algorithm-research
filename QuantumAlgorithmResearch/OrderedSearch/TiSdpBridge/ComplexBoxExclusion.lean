/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith

namespace QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge

/-- Bounds on the absolute real and imaginary parts give the corresponding sum-of-squares upper
bound on the squared complex norm. -/
theorem normSq_le_of_abs_le (z : ℂ) (a b : ℝ)
    (hre : |z.re| ≤ a) (him : |z.im| ≤ b) :
    Complex.normSq z ≤ a ^ 2 + b ^ 2 := by
  have ha : 0 ≤ a := le_trans (abs_nonneg _) hre
  have hb : 0 ≤ b := le_trans (abs_nonneg _) him
  have hr : z.re ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) ha).mpr hre
  have hi : z.im ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.im) hb).mpr him
  simpa only [Complex.normSq_apply, pow_two] using add_le_add hr hi

/-- A translated rectangular enclosure gives the stated upper bound on the squared complex norm. -/
theorem normSq_le_of_translated_abs_le (z : ℂ) (cx cy a b : ℝ)
    (hre : |z.re - cx| ≤ a) (him : |z.im - cy| ≤ b) :
    Complex.normSq z ≤ (|cx| + a) ^ 2 + (|cy| + b) ^ 2 := by
  have hreal : |z.re| ≤ |cx| + a := by
    calc
      |z.re| = |(z.re - cx) + cx| := by rw [sub_add_cancel]
      _ ≤ |z.re - cx| + |cx| := abs_add_le _ _
      _ ≤ |cx| + a := by linarith
  have himag : |z.im| ≤ |cy| + b := by
    calc
      |z.im| = |(z.im - cy) + cy| := by rw [sub_add_cancel]
      _ ≤ |z.im - cy| + |cy| := abs_add_le _ _
      _ ≤ |cy| + b := by linarith
  exact normSq_le_of_abs_le z (|cx| + a) (|cy| + b) hreal himag

/-- A radius bound around a real center gives the center magnitude minus radius as a lower bound
on absolute value. -/
theorem abs_center_sub_radius_le_abs (x center radius : ℝ)
    (hbox : |x - center| ≤ radius) :
    |center| - radius ≤ |x| := by
  have htri : |center| ≤ |center - x| + |x| := by
    simpa only [sub_add_cancel] using (abs_add_le (center - x) x)
  rw [abs_sub_comm] at htri
  linarith

/-- A translated rectangular enclosure gives the stated sum-of-squared-coordinate lower bound on
the squared complex norm. -/
theorem normSq_ge_of_translated_abs_le (z : ℂ) (cx cy a b : ℝ)
    (hre : |z.re - cx| ≤ a) (him : |z.im - cy| ≤ b) :
    (max 0 (|cx| - a)) ^ 2 + (max 0 (|cy| - b)) ^ 2 ≤
      Complex.normSq z := by
  have hre_low : max 0 (|cx| - a) ≤ |z.re| := by
    apply max_le
    · exact abs_nonneg _
    · exact abs_center_sub_radius_le_abs _ _ _ hre
  have him_low : max 0 (|cy| - b) ≤ |z.im| := by
    apply max_le
    · exact abs_nonneg _
    · exact abs_center_sub_radius_le_abs _ _ _ him
  have hre_sq : (max 0 (|cx| - a)) ^ 2 ≤ z.re ^ 2 := by
    have h := (sq_le_sq₀ (le_max_left 0 (|cx| - a))
      (abs_nonneg z.re)).mpr hre_low
    simpa only [sq_abs] using h
  have him_sq : (max 0 (|cy| - b)) ^ 2 ≤ z.im ^ 2 := by
    have h := (sq_le_sq₀ (le_max_left 0 (|cy| - b))
      (abs_nonneg z.im)).mpr him_low
    simpa only [sq_abs] using h
  simpa only [Complex.normSq_apply, pow_two] using add_le_add hre_sq him_sq

end QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge

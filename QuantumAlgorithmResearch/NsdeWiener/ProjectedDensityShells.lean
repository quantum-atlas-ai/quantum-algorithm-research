module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Gaussian shell bounds for the projected terminal law
-/

namespace QuantumAlgorithmResearch.NsdeWiener

private theorem gaussian_shell_le_telescoping (c R : ℝ) (hc : 0 < c) (hR : 2 ≤ R) :
    R ^ 5 * Real.exp (-(c * R ^ 2)) ≤
      (24 / c ^ 4) * (1 / (R - 1) - 1 / R) := by
  have hRPos : 0 < R := by linarith only [hR]
  have hPrevPos : 0 < R - 1 := by linarith only [hR]
  have hArgument : 0 < c * R ^ 2 := mul_pos hc (sq_pos_of_pos hRPos)
  have hSeries : (c * R ^ 2) ^ 4 / 24 ≤ Real.exp (c * R ^ 2) := by
    simpa [Nat.factorial_succ] using
      Real.pow_div_factorial_le_exp (c * R ^ 2) hArgument.le 4
  have hExp : (c * R ^ 2) ^ 4 ≤ Real.exp (c * R ^ 2) * 24 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).1 hSeries
  have hReciprocal : Real.exp (-(c * R ^ 2)) ≤ 24 / (c * R ^ 2) ^ 4 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (pow_pos hArgument 4)).2
    calc
      _ = (c * R ^ 2) ^ 4 / Real.exp (c * R ^ 2) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hExp)
  have hPowers : (R - 1) * R ≤ R ^ 3 := by
    calc
      _ ≤ R * R := mul_le_mul_of_nonneg_right (by linarith only) hRPos.le
      _ = R ^ 2 * 1 := by ring
      _ ≤ R ^ 2 * R :=
        mul_le_mul_of_nonneg_left (by linarith only [hR]) (sq_nonneg R)
      _ = _ := by ring
  have hTelescope : 1 / (R - 1) - 1 / R = 1 / ((R - 1) * R) := by
    field_simp [hPrevPos.ne', hRPos.ne']
    ring
  calc
    _ ≤ R ^ 5 * (24 / (c * R ^ 2) ^ 4) :=
      mul_le_mul_of_nonneg_left hReciprocal (pow_nonneg hRPos.le 5)
    _ = (24 / c ^ 4) * (1 / R ^ 3) := by
      field_simp [hc.ne', hRPos.ne']
    _ ≤ (24 / c ^ 4) * (1 / ((R - 1) * R)) :=
      mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (mul_pos hPrevPos hRPos) hPowers) (by positivity)
    _ = _ := by rw [hTelescope]

/-- The Gaussian tail budget absorbs the inverse fifth power of the
square root of a shell-dependent window length. The bound is uniform
in the number of outer shells and uses their actual varying windows. -/
public theorem gaussian_shrinking_window_shell_sum_le
    (c k : ℝ) (hc : 0 < c) (hk : 0 < k) (w : ℕ → ℝ)
    (hw : ∀ j : ℕ, k / ((j : ℝ) + 2) ≤ w j) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.exp (-(c * ((j : ℝ) + 2) ^ 2)) / (w j) ^ 5) ≤
      24 / (c ^ 4 * k ^ 5) := by
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hTerm (j : ℕ) :
      Real.exp (-(c * ((j : ℝ) + 2) ^ 2)) / (w j) ^ 5 ≤
        (24 / (c ^ 4 * k ^ 5)) * (f j - f (j + 1)) := by
    let R : ℝ := (j : ℝ) + 2
    have hR : 2 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hRPos : 0 < R := by linarith only [hR]
    have hkR : 0 < k / R := div_pos hk hRPos
    have hLast : R = ((j + 1 : ℕ) : ℝ) + 1 := by
      simp only [R, Nat.cast_add, Nat.cast_one]
      ring
    have hPrev : R - 1 = (j : ℝ) + 1 := by
      dsimp only [R]
      ring
    have hDiff : 1 / (R - 1) - 1 / R = f j - f (j + 1) := by
      rw [hPrev, hLast]
    change Real.exp (-(c * R ^ 2)) / (w j) ^ 5 ≤ _
    calc
      _ ≤ Real.exp (-(c * R ^ 2)) / (k / R) ^ 5 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hkR 5)
          (pow_le_pow_left₀ hkR.le (hw j) 5)
      _ = (1 / k ^ 5) * (R ^ 5 * Real.exp (-(c * R ^ 2))) := by
        rw [div_pow, div_div_eq_mul_div]
        ring
      _ ≤ (1 / k ^ 5) * ((24 / c ^ 4) * (f j - f (j + 1))) := by
        rw [← hDiff]
        exact mul_le_mul_of_nonneg_left (gaussian_shell_le_telescoping c R hc hR)
          (by positivity)
      _ = _ := by rw [div_mul_eq_div_div]; ring
  have hSum : (∑ j ∈ Finset.range m, (f j - f (j + 1))) = f 0 - f m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hEnd : f 0 - f m ≤ 1 := by
    have hNonneg : 0 ≤ f m := by
      dsimp only [f]
      positivity
    have hZero : f 0 = 1 := by norm_num [f]
    linarith only [hNonneg, hZero]
  calc
    _ ≤ ∑ j ∈ Finset.range m, (24 / (c ^ 4 * k ^ 5)) * (f j - f (j + 1)) :=
      Finset.sum_le_sum fun j _ => hTerm j
    _ = (24 / (c ^ 4 * k ^ 5)) * (f 0 - f m) := by rw [← Finset.mul_sum, hSum]
    _ ≤ (24 / (c ^ 4 * k ^ 5)) * 1 := mul_le_mul_of_nonneg_left hEnd (by positivity)
    _ = _ := mul_one _

end QuantumAlgorithmResearch.NsdeWiener

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

# Coherent path error from a finite probability budget

The error in a direct sum of labelled unit vectors is governed by its
weighted squared branch errors. This retains the effect of relative phases.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- For orthogonal path labels the squared direct-sum error is bounded by
the squared good-branch accuracy plus four times the total bad mass. -/
public theorem coherent_path_squared_error_le
    {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    (w : I → ℝ) (good : Finset I) (actual target : I → E) (eta delta : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hMass : ∑ i, w i = 1)
    (hactual : ∀ i, ‖actual i‖ ≤ 1) (htarget : ∀ i, ‖target i‖ ≤ 1)
    (hgood : ∀ i ∈ good, ‖actual i - target i‖ ≤ eta)
    (hbad : (∑ i, if i ∈ good then 0 else w i) ≤ delta) :
    (∑ i, w i * ‖actual i - target i‖ ^ 2) ≤ eta ^ 2 + 4 * delta := by
  have htwo (i : I) : ‖actual i - target i‖ ≤ 2 := by
    calc
      _ ≤ ‖actual i‖ + ‖target i‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hactual i) (htarget i)
      _ = _ := by norm_num
  have hfour (i : I) : ‖actual i - target i‖ ^ 2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (htwo i) 2
      _ = _ := by norm_num
  have hpoint (i : I) :
      w i * ‖actual i - target i‖ ^ 2 ≤
        w i * eta ^ 2 + (if i ∈ good then 0 else w i) * 4 := by
    by_cases hi : i ∈ good
    · simpa only [ite_eq_left hi, zero_mul, add_zero] using
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hgood i hi) 2) (hw i))
    · rw [ite_eq_right hi]
      exact (mul_le_mul_of_nonneg_left (hfour i) (hw i)).trans
        (le_add_of_nonneg_left (mul_nonneg (hw i) (sq_nonneg eta)))
  calc
    _ ≤ ∑ i, (w i * eta ^ 2 + (if i ∈ good then 0 else w i) * 4) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = eta ^ 2 + (∑ i, if i ∈ good then 0 else w i) * 4 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul]
    _ ≤ _ := by linarith only [hbad]

/-- A cap on conditional gains transfers the original bad mass into the
normalized tilted law. Orthogonal labels then control the squared
coherent output error, including branch-dependent phases. -/
public theorem coherent_tilted_guard_squared_error_le
    {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    (p gain : I → ℝ) (good : Finset I) (actual target : I → E)
    (mass cap eta delta : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hGain : ∀ i, 0 ≤ gain i)
    (hCap : ∀ i, gain i ≤ cap) (hCapNonneg : 0 ≤ cap)
    (hMass : ∑ i, p i * gain i = mass) (hMassPos : 0 < mass)
    (hActual : ∀ i, ‖actual i‖ ≤ 1) (hTarget : ∀ i, ‖target i‖ ≤ 1)
    (hGood : ∀ i ∈ good, ‖actual i - target i‖ ≤ eta)
    (hBad : (∑ i, if i ∈ good then 0 else p i) ≤ delta) :
    (∑ i, (p i * gain i / mass) * ‖actual i - target i‖ ^ 2) ≤
      eta ^ 2 + 4 * (delta * cap / mass) := by
  let w (i : I) : ℝ := p i * gain i / mass
  have hw (i : I) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (hp i) (hGain i)) hMassPos.le
  have hwMass : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, hMass, div_self hMassPos.ne']
  have hTiltBad : (∑ i, if i ∈ good then 0 else w i) ≤ delta * cap / mass := by
    calc
      _ ≤ ∑ i, (if i ∈ good then 0 else p i) * cap / mass := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ good
        · simp only [ite_eq_left hi, zero_mul, zero_div, le_refl]
        · simp only [ite_eq_right hi, w]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCap i) (hp i)) hMassPos.le
      _ = (∑ i, if i ∈ good then 0 else p i) * cap / mass := by
        rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ delta * cap / mass := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBad hCapNonneg) hMassPos.le
  exact coherent_path_squared_error_le w good actual target eta (delta * cap / mass)
    hw hwMass hActual hTarget hGood hTiltBad

/-- Changing the path probabilities with fixed phase conventions incurs
squared amplitude error at most the sum of their absolute mass differences. -/
public theorem coherent_path_probability_error_le
    {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2) ≤ ∑ i, |p i - q i| := by
  apply Finset.sum_le_sum
  intro i _
  rcases le_total (p i) (q i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hc := mul_nonneg (Real.sqrt_nonneg (p i)) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
    nlinarith only [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i), hc]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hc := mul_nonneg (Real.sqrt_nonneg (q i)) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
    nlinarith only [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i), hc]

end QuantumAlgorithmResearch.NsdeWiener

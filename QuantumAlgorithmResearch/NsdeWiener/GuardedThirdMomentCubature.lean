module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Positive cubature for the third moment of guarded Wiener residuals

Asymmetric pairs supply the signed cubic coefficient. The remaining
quadratic form has a uniform positive margin for symmetric columns.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Polarize a cubic monomial using four directions of length at most
three when the inputs are coordinate evaluations. -/
public theorem guarded_cubic_polarization (a b c : ℝ) :
    24 * (a * b * c) =
      (a + b + c) ^ 3 - (a + b - c) ^ 3 -
        (a - b + c) ^ 3 - (-a + b + c) ^ 3 := by
  ring

/-- For the four polarized directions, bilinear readouts retain only
the terms formed from the same coordinate. This makes the consumed
covariance diagonal in the whitening basis. -/
public theorem guarded_four_direction_covariance (a b c x y z : ℝ) :
    (a + b + c) * (x + y + z) + (a + b - c) * (x + y - z) +
      (a - b + c) * (x - y + z) + (-a + b + c) * (-x + y + z) =
      4 * (a * x + b * y + c * z) := by
  ring

/-- The two atoms at scales `L` and `-(L/2)` have nonnegative
weights, zero mean, the specified mixed third moment, and an explicit
second moment that decreases with `L`. -/
public theorem guarded_positive_pair_moments
    (c L a b v : ℝ) (hc : 0 ≤ c) (hL : 0 < L) :
    let p := 4 * c / (3 * L ^ 3)
    0 ≤ p ∧ 0 ≤ 2 * p ∧ p + 2 * p = 4 * c / L ^ 3 ∧
      p * (L * a) + (2 * p) * (-(L / 2) * a) = 0 ∧
      p * ((L * a) * (L * b)) +
        (2 * p) * ((-(L / 2) * a) * (-(L / 2) * b)) = (2 * c / L) * a * b ∧
      p * ((L * a) * (L * b) * (L * v)) +
        (2 * p) * ((-(L / 2) * a) * (-(L / 2) * b) * (-(L / 2) * v)) =
          c * a * b * v := by
  dsimp only
  have hp : 0 ≤ 4 * c / (3 * L ^ 3) :=
    div_nonneg (mul_nonneg (by positivity) hc) (by positivity)
  refine ⟨hp, mul_nonneg (by positivity) hp, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [hL.ne'] <;> ring

/-- Splitting a signed cubic coefficient into its positive and
negative parts realizes it on four fixed atom positions. -/
public theorem guarded_signed_pairs_cubic
    (c L a b v : ℝ) (hL : 0 < L) :
    let p := 4 * max c 0 / (3 * L ^ 3)
    let n := 4 * max (-c) 0 / (3 * L ^ 3)
    (p * ((L * a) * (L * b) * (L * v)) +
        (2 * p) * ((-(L / 2) * a) * (-(L / 2) * b) * (-(L / 2) * v))) +
      (n * ((L * -a) * (L * -b) * (L * -v)) +
        (2 * n) * ((-(L / 2) * -a) * (-(L / 2) * -b) * (-(L / 2) * -v))) =
      c * a * b * v := by
  obtain ⟨_, _, _, _, _, hPos⟩ :=
    guarded_positive_pair_moments (max c 0) L a b v (le_max_right _ _) hL
  obtain ⟨_, _, _, _, _, hNeg⟩ :=
    guarded_positive_pair_moments (max (-c) 0) L (-a) (-b) (-v) (le_max_right _ _) hL
  dsimp only
  rw [hPos, hNeg]
  have hSigned : max c 0 - max (-c) 0 = c := by
    by_cases hc : 0 ≤ c
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
    · have hcn : c ≤ 0 := le_of_not_ge hc
      rw [max_eq_right hcn, max_eq_left (neg_nonneg.mpr hcn), zero_sub, neg_neg]
  calc
    _ = (max c 0 - max (-c) 0) * a * b * v := by ring
    _ = _ := by rw [hSigned]

/-- Cubic pairs in directions of length at most three leave at least
half the target quadratic form available for symmetric columns. The
hypotheses are stated on an arbitrary scalar readout of that form. -/
public theorem guarded_remaining_covariance_bounds
    {I : Type*} [Fintype I] (weight readout : I → ℝ) (L q : ℝ)
    (hL : 0 < L) (hq : 0 ≤ q) (hw : ∀ i, 0 ≤ weight i)
    (hshort : ∀ i, readout i ^ 2 ≤ 9 * q)
    (hcap : 36 * (∑ i, weight i) ≤ L) :
    q / 2 ≤ q - (∑ i, (2 * weight i / L) * readout i ^ 2) ∧
      q - (∑ i, (2 * weight i / L) * readout i ^ 2) ≤ q := by
  have hnonneg (i : I) : 0 ≤ 2 * weight i / L :=
    div_nonneg (mul_nonneg (by positivity) (hw i)) hL.le
  have hsum_nonneg : 0 ≤ ∑ i, (2 * weight i / L) * readout i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hnonneg i) (sq_nonneg _))
  have hsum_upper :
      (∑ i, (2 * weight i / L) * readout i ^ 2) ≤
        (18 * q / L) * ∑ i, weight i := by
    calc
      _ ≤ ∑ i, (2 * weight i / L) * (9 * q) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hshort i) (hnonneg i))
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
  have hhalf : (18 * q / L) * (∑ i, weight i) ≤ q / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hL).2
    nlinarith [mul_le_mul_of_nonneg_left hcap hq]
  exact ⟨by linarith [hsum_upper.trans hhalf], by linarith⟩

end QuantumAlgorithmResearch.NsdeWiener

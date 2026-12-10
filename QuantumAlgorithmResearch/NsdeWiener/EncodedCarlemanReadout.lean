module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Checkpoint readout without tensor dimension loss

The amplitudes on the degree register give the normalization of the encoded
initial lift. The constant-coordinate interference therefore recovers a
physical coordinate with a multiplier uniform in the truncation order.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Squared norm of the weighted lift with initial radius ratio q and
degrees from zero through N. -/
public noncomputable def encodedLiftNormSq (q : ℝ) (N : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range N, (q ^ 2) ^ (k + 1) / ((k : ℝ) + 1)

/-- When the truncation scale is at least twice the initial radius,
the degree-normalization cost is bounded uniformly in the degree cutoff. -/
public theorem encoded_lift_norm_sq_bounds (q : ℝ) (N : ℕ)
    (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2) :
    1 ≤ encodedLiftNormSq q N ∧ encodedLiftNormSq q N ≤ 4 / 3 := by
  have hq2 : q ^ 2 ≤ (1 / 4 : ℝ) := by
    calc
      q ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hq hhalf 2
      _ = 1 / 4 := by norm_num
  have hterm (k : ℕ) :
      (q ^ 2) ^ (k + 1) / ((k : ℝ) + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    exact (div_le_self (by positivity) hk).trans
      (pow_le_pow_left₀ (sq_nonneg q) hq2 (k + 1))
  have hsum (m : ℕ) :
      (∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ (k + 1)) =
        (1 - (1 / 4 : ℝ) ^ m) / 3 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [pow_succ]
        ring
  unfold encodedLiftNormSq
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => by positivity)
  · calc
      _ ≤ 1 + ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1) :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm k)
      _ = 1 + (1 - (1 / 4 : ℝ) ^ N) / 3 := by rw [hsum]
      _ ≤ 4 / 3 := by linarith only [pow_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)) N]

/-- A signed joint success-and-interference estimate recovers the physical
coordinate with additive error bounded independently of the lift dimension. -/
public theorem encoded_checkpoint_readout
    (q r shift : ℝ) (N : ℕ) (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2)
    (hr : 0 ≤ r) (hshift : shift ≤ 1 / 4) {physical exactMean observed error : ℝ}
    (hideal : exactMean * (r * encodedLiftNormSq q N) =
      2 * Real.exp (-(2 * shift)) * physical)
    (herror : |observed - exactMean| ≤ error) :
    |(r * encodedLiftNormSq q N * Real.exp (2 * shift) / 2) * observed - physical| ≤
      (2 * r / 3) * Real.exp (1 / 2) * error := by
  have hB := encoded_lift_norm_sq_bounds q N hq hhalf
  let factor := r * encodedLiftNormSq q N * Real.exp (2 * shift) / 2
  have hB_nonneg : 0 ≤ encodedLiftNormSq q N := zero_le_one.trans hB.1
  have hfactor_nonneg : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hExp : Real.exp (2 * shift) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor_bound : factor ≤ (2 * r / 3) * Real.exp (1 / 2) := by
    calc
      factor = (r / 2) * (encodedLiftNormSq q N * Real.exp (2 * shift)) := by
        dsimp [factor]
        ring
      _ ≤ (r / 2) * ((4 / 3) * Real.exp (1 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hB.2 hExp (Real.exp_nonneg _) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hRecover : factor * exactMean = physical := by
    calc
      _ = exactMean * (r * encodedLiftNormSq q N) * Real.exp (2 * shift) / 2 := by
        dsimp [factor]
        ring
      _ = (Real.exp (-(2 * shift)) * Real.exp (2 * shift)) * physical := by
        rw [hideal]
        ring
      _ = physical := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  change |factor * observed - physical| ≤ _
  calc
    _ = factor * |observed - exactMean| := by
      rw [← hRecover, ← mul_sub, abs_mul, abs_of_nonneg hfactor_nonneg]
    _ ≤ factor * error := mul_le_mul_of_nonneg_left herror hfactor_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor_bound ((abs_nonneg _).trans herror)

end QuantumAlgorithmResearch.NsdeWiener

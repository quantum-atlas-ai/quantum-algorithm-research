module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Positive overlap and coherent Schmidt cleanup

The sum of two projections minus the identity has opposite eigenvalues
on the sum and difference of a positive-overlap pair. Its sign swaps the
pair with a common phase. A singular cutoff pays squared Schmidt weights
when a cleanup routine treats small components arbitrarily.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Two mutually projected directions give the eigenpair of the sum of
the projections minus the identity. -/
public theorem projected_overlap_eigenpairs
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P Q : E →ₗ[ℝ] E) (r q : E) (overlap : ℝ)
    (hPr : P r = r) (hPq : P q = overlap • r)
    (hQr : Q r = overlap • q) (hQq : Q q = q) :
    P (r + q) + Q (r + q) - (r + q) = overlap • (r + q) ∧
      P (r - q) + Q (r - q) - (r - q) = (-overlap) • (r - q) := by
  constructor
  · simp only [map_add, hPr, hPq, hQr, hQq, smul_add]
    module
  · simp only [map_sub, hPr, hPq, hQr, hQq, smul_sub, neg_smul]
    module

/-- The spectral sign interchanges a positive-overlap pair with positive
phase. The input hypotheses express the sign action on genuine positive
and negative eigenvectors of the projected walk's compression. -/
public theorem projected_overlap_sign_swaps
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P Q S : E →ₗ[ℝ] E) (r q : E) (overlap : ℝ)
    (hOverlap : 0 < overlap)
    (hPr : P r = r) (hPq : P q = overlap • r)
    (hQr : Q r = overlap • q) (hQq : Q q = q)
    (hPos : ∀ (z : E) (c : ℝ), 0 < c → P z + Q z - z = c • z → S z = z)
    (hNeg : ∀ (z : E) (c : ℝ), c < 0 → P z + Q z - z = c • z → S z = -z) :
    S r = q ∧ S q = r := by
  obtain ⟨hPlus, hMinus⟩ := projected_overlap_eigenpairs P Q r q overlap hPr hPq hQr hQq
  have hSignPlus : S (r + q) = r + q := hPos _ _ hOverlap hPlus
  have hSignMinus : S (r - q) = -(r - q) := hNeg _ _ (neg_neg_of_pos hOverlap) hMinus
  constructor
  · calc
      S r = S ((1 / 2 : ℝ) • ((r + q) + (r - q))) :=
        congrArg S (by module)
      _ = q := by
        rw [map_smul, map_add, hSignPlus, hSignMinus]
        module
  · calc
      S q = S ((1 / 2 : ℝ) • ((r + q) - (r - q))) :=
        congrArg S (by module)
      _ = r := by
        rw [map_smul, map_sub, hSignPlus, hSignMinus]
        module

/-- The squared norm of a Schmidt-weighted cleanup error has a bounded
large-component term and a rank times cutoff-squared small-component term. -/
public theorem polar_schmidt_cutoff_error_le
    {ι : Type*} [Fintype ι] (singular squaredError : ι → ℝ)
    (cutoff goodError : ℝ)
    (hs : ∀ i, 0 ≤ singular i) (hgood : 0 ≤ goodError)
    (hMass : (∑ i, singular i ^ 2) ≤ 1)
    (hLarge : ∀ i, cutoff ≤ singular i → squaredError i ≤ goodError)
    (hAll : ∀ i, squaredError i ≤ 4) :
    (∑ i, singular i ^ 2 * squaredError i) ≤
      goodError + 4 * (Fintype.card ι : ℝ) * cutoff ^ 2 := by
  have hPoint (i : ι) :
      singular i ^ 2 * squaredError i ≤ goodError * singular i ^ 2 + 4 * cutoff ^ 2 := by
    by_cases hi : cutoff ≤ singular i
    · calc
        _ ≤ singular i ^ 2 * goodError :=
          mul_le_mul_of_nonneg_left (hLarge i hi) (sq_nonneg _)
        _ = goodError * singular i ^ 2 := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hsq := pow_le_pow_left₀ (hs i) (le_of_lt (lt_of_not_ge hi)) 2
      calc
        _ ≤ singular i ^ 2 * 4 := mul_le_mul_of_nonneg_left (hAll i) (sq_nonneg _)
        _ ≤ cutoff ^ 2 * 4 := mul_le_mul_of_nonneg_right hsq (by norm_num)
        _ = 4 * cutoff ^ 2 := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hgood (sq_nonneg _))
  calc
    _ ≤ ∑ i, (goodError * singular i ^ 2 + 4 * cutoff ^ 2) :=
      Finset.sum_le_sum (fun i _ => hPoint i)
    _ = goodError * (∑ i, singular i ^ 2) + 4 * (Fintype.card ι : ℝ) * cutoff ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left hMass hgood)
        (le_rfl : 4 * (Fintype.card ι : ℝ) * cutoff ^ 2 ≤ 4 * (Fintype.card ι : ℝ) * cutoff ^ 2)

end QuantumAlgorithmResearch.NsdeWiener

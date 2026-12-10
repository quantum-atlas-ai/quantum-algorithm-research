module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedLinearWitness

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict consumer for the revealed-endpoint linear variance -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedLinearWitnessRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Two affine witnesses survive a centered revealed terminal innovation.
Their squared intercept energy times the actual first-coordinate second
moment lower-bounds the two-copy area of the physical terminal outputs. -/
theorem terminal_area_retains_two_linear_witnesses
    {I R : Type*} [Fintype I] [Fintype R] (weight innovation center : I → ℝ)
    (kernel noise : I → R → ℝ) (intercept slope : Fin 2 → ℝ)
    (initialCoordinate responseScale witnessScale : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hMass : ∑ i, weight i = 1)
    (hMean : ∑ i, weight i * innovation i = 0)
    (hKernelMass : ∀ i, ∑ u, kernel i u = 1)
    (hNoiseMean : ∀ i, ∑ u, kernel i u * noise i u = 0)
    (hVar : ∀ i, witnessScale ^ 2 * (∑ k, (intercept k + slope k * innovation i) ^ 2) ≤
      ∑ u, kernel i u * noise i u ^ 2) :
    let x (i : I) := initialCoordinate + responseScale * innovation i
    2 * (∑ i, weight i * x i ^ 2) * (witnessScale ^ 2 * ∑ k, intercept k ^ 2) ≤
      ∑ i, ∑ j, (weight i * weight j) *
        (∑ u, ∑ v, (kernel i u * kernel j v) *
          (x i * (center j + noise j v) - x j * (center i + noise i u)) ^ 2) := by
  intro x
  have hEnergy : (∑ k, intercept k ^ 2) ≤
      ∑ i, weight i * (∑ k, (intercept k + slope k * innovation i) ^ 2) := by
    rw [tagged_affine_witness_energy weight innovation intercept slope hMass hMean]
    exact le_add_of_nonneg_right (mul_nonneg
      (Finset.sum_nonneg fun k _ => sq_nonneg (slope k))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (innovation i))))
  have hAverage :
      witnessScale ^ 2 * (∑ k, intercept k ^ 2) ≤
        ∑ i, weight i * (∑ u, kernel i u * noise i u ^ 2) := by
    calc
      _ ≤ witnessScale ^ 2 * (∑ i, weight i *
          (∑ k, (intercept k + slope k * innovation i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)
      _ = ∑ i, weight i * (witnessScale ^ 2 *
          (∑ k, (intercept k + slope k * innovation i) ^ 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hVar i) (hw i))
  have hSecond : 0 ≤ ∑ i, weight i * x i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg (x i)))
  have hScaled := mul_le_mul_of_nonneg_left hAverage
    (show 0 ≤ 2 * (∑ i, weight i * x i ^ 2) from mul_nonneg (by norm_num) hSecond)
  exact hScaled.trans
    (tagged_conditioned_area_lower weight x center kernel noise hw hKernelMass hNoiseMean)

end QuantumAlgorithmResearchTests.NsdeWienerTaggedLinearWitnessRegression

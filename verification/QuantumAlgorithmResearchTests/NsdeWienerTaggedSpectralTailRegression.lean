module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedSpectralTail

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict consumers for the tagged least Schmidt tail -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedSpectralTailRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators Classical

/-- An unnormalized physical area floor and a two-copy fourth-radius
moment cap bound the determinant of the normalized terminal mixture. -/
theorem normalized_terminal_det_controls_area_floor
    {ι : Type*} [Fintype ι] (weight x y radius : ι → ℝ) (floor momentCap : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hrad : ∀ i, 0 < radius i)
    (hradSq : ∀ i, radius i ^ 2 = x i ^ 2 + y i ^ 2) :
    let raw := ∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2
    let weighted := ∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2 *
      ((x i ^ 2 + y i ^ 2) * (x j ^ 2 + y j ^ 2))
    let det := (∑ i, weight i * (x i / radius i) ^ 2) *
        (∑ i, weight i * (y i / radius i) ^ 2) -
      (∑ i, weight i * (x i / radius i) * (y i / radius i)) ^ 2
    0 < floor → floor ≤ raw → weighted ≤ momentCap * raw →
      floor ≤ 2 * det * momentCap := by
  intro raw weighted det hFloorPos hFloor hMoment
  have hRawPos : 0 < raw := hFloorPos.trans_le hFloor
  have hDetPos : 0 ≤ 2 * det := by
    change 0 ≤ 2 * ((∑ i, weight i * (x i / radius i) ^ 2) *
      (∑ i, weight i * (y i / radius i) ^ 2) -
      (∑ i, weight i * (x i / radius i) * (y i / radius i)) ^ 2)
    rw [tagged_direction_mixture_det_twice weight (fun i => x i / radius i)
      (fun i => y i / radius i)]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hweight i) (hweight j)) (sq_nonneg _)
  have hWeightedEq :
      (∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2 *
        (radius i * radius j) ^ 2) = weighted := by
    simp only [weighted, mul_pow, hradSq]
  have hCS : raw ^ 2 ≤ (2 * det) * weighted := by
    rw [← hWeightedEq]
    exact tagged_normalized_area_moment_le weight x y radius hweight hrad
  have hCancel : raw * raw ≤ (2 * det * momentCap) * raw := by
    calc
      _ = raw ^ 2 := by ring
      _ ≤ (2 * det) * weighted := hCS
      _ ≤ (2 * det) * (momentCap * raw) := mul_le_mul_of_nonneg_left hMoment hDetPos
      _ = _ := by ring
  exact hFloor.trans (le_of_mul_le_mul_right hCancel hRawPos)

/-- A finite conditional law for the fine least eigenvalue gives the
observed cutoff bound after quantization and subsequent perturbation. -/
theorem finite_conditional_schmidt_tail_after_rounding
    {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    (weight actual observed threshold : ι → ℝ) (kernel fine : ι → ζ → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (ht : ∀ i, 0 < threshold i)
    (hk : ∀ i j, 0 ≤ kernel i j) (hFine : ∀ i j, 0 ≤ fine i j)
    (hKMass : ∀ i, ∑ j, kernel i j = 1)
    (hConcave : ∀ i, (∑ j, kernel i j * fine i j) ≤ observed i) :
    (∑ i, weight i * (if actual i ≤ threshold i then actual i else 0)) ≤
      (∑ i, weight i * |actual i - observed i|) +
        ∑ i, weight i * (2 * threshold i *
          ∑ j, if fine i j ≤ 4 * threshold i then kernel i j else 0) := by
  have hProbability (i : ι) (hi : observed i ≤ 2 * threshold i) :
      (1 / 2 : ℝ) ≤ ∑ j, if fine i j ≤ 4 * threshold i then kernel i j else 0 := by
    let small (j : ζ) := if fine i j ≤ 4 * threshold i then kernel i j else 0
    let large (j : ζ) := if fine i j ≤ 4 * threshold i then 0 else kernel i j
    have hSplit : (∑ j, small j) + (∑ j, large j) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ j, kernel i j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : fine i j ≤ 4 * threshold i <;> simp [small, large, hj]
        _ = 1 := hKMass i
    have hTail : (4 * threshold i) * (∑ j, large j) ≤ 2 * threshold i := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans ((hConcave i).trans hi)
      by_cases hj : fine i j ≤ 4 * threshold i
      · simpa only [large, ite_eq_left hj, mul_zero] using mul_nonneg (hk i j) (hFine i j)
      · simpa only [large, ite_eq_right hj, mul_comm (4 * threshold i) (kernel i j)] using
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hj)) (hk i j)
    have hLarge : (∑ j, large j) ≤ (1 / 2 : ℝ) := by
      apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : 0 < (4 : ℝ)) (ht i))).mp
      calc
        _ ≤ 2 * threshold i := hTail
        _ = _ := by ring
    change (1 / 2 : ℝ) ≤ ∑ j, small j
    linarith only [hSplit, hLarge]
  apply (tagged_small_schmidt_mass_transfer weight observed actual threshold hweight
    (fun i => (ht i).le)).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hweight i)
  by_cases hi : observed i ≤ 2 * threshold i
  · rw [ite_eq_left hi]
    calc
      _ = (2 * threshold i) * (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hProbability i hi) (mul_nonneg (by norm_num) (ht i).le)
  · rw [ite_eq_right hi]
    exact mul_nonneg (mul_nonneg (by norm_num) (ht i).le) (Finset.sum_nonneg fun j _ =>
      by split <;> simp [hk i j])

end QuantumAlgorithmResearchTests.NsdeWienerTaggedSpectralTailRegression

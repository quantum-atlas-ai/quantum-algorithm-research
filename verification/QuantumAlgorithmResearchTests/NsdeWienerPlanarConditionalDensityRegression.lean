module

public import QuantumAlgorithmResearch.NsdeWiener.PlanarConditionalDensity

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed response of an actual finite conditional covariance
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerPlanarConditionalDensityRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- Averaging the physical first-diagonal quadratic terms of a finite
conditional ensemble gives signed bias when its mixed second moment is
small relative to the second-coordinate energy. For centered increments,
the three weighted second moments are the conditional covariance entries. -/
theorem planar_conditional_ensemble_quadratic_response_le
    {I : Type*} [Fintype I] (weight stepX stepY : I → ℝ)
    (x y : ℝ) (hx : 0 < x) (hy : |y| ≤ x / 4) (hw : ∀ i, 0 ≤ weight i)
    (hCross : |∑ i, weight i * (stepX i * stepY i)| ≤
      (∑ i, weight i * (stepY i) ^ 2) / 8) :
    (∑ i, weight i * planarDiagonalQuadratic x y (stepX i) (stepY i)) ≤
      -(∑ i, weight i * (stepY i) ^ 2) / (4 * (x ^ 2 + y ^ 2)) := by
  let n := x ^ 2 + y ^ 2
  let cxx := ∑ i, weight i * (stepX i) ^ 2
  let cxy := ∑ i, weight i * (stepX i * stepY i)
  let cyy := ∑ i, weight i * (stepY i) ^ 2
  let qxx := y ^ 2 * (y ^ 2 - 3 * x ^ 2) / n ^ 3
  let qxy := 4 * x * y * (x ^ 2 - y ^ 2) / n ^ 3
  let qyy := x ^ 2 * (3 * y ^ 2 - x ^ 2) / n ^ 3
  have hn : 0 < n := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg y)
  have hxx : 0 ≤ cxx := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hyy : 0 ≤ cyy := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  calc
    _ = ∑ i, (qxx * (weight i * (stepX i) ^ 2) +
          qxy * (weight i * (stepX i * stepY i)) +
          qyy * (weight i * (stepY i) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [planar_diagonal_quadratic_coefficients x y (stepX i) (stepY i) hn.ne']
      dsimp only [qxx, qxy, qyy, n]
      ring
    _ = qxx * cxx + qxy * cxy + qyy * cyy := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, cxx, cxy, cyy]
    _ = (y ^ 2 * (y ^ 2 - 3 * x ^ 2) * cxx + 4 * x * y * (x ^ 2 - y ^ 2) * cxy +
          x ^ 2 * (3 * y ^ 2 - x ^ 2) * cyy) / n ^ 3 := by
      dsimp only [qxx, qxy, qyy]
      ring
    _ ≤ _ := planar_sector_covariance_response_le x y cxx cxy cyy hx hy hxx hyy hCross

/-- A conditional third moment with quadratic shell mass scaling yields
a second-order total error when the innermost radius equals the physical
root mean square error. This is the high-radius part of the covariance
matching estimate. -/
theorem conditional_cubic_dyadic_risk_le
    (thirdMoment : ℕ → ℝ) (levels : ℕ) (eta bound : ℝ)
    (hEta : 0 < eta) (hBound : 0 ≤ bound)
    (hMoment : ∀ j < levels, thirdMoment j ≤
      (bound * eta ^ 3) * (eta * (2 : ℝ) ^ j) ^ 2) :
    (∑ j ∈ Finset.range levels, thirdMoment j / (eta * (2 : ℝ) ^ j) ^ 3) ≤
      2 * bound * eta ^ 2 := by
  calc
    _ ≤ 2 * (bound * eta ^ 3) / eta :=
      dyadic_inverse_cubic_moment_sum_le thirdMoment levels eta (bound * eta ^ 3)
        hEta (mul_nonneg hBound (pow_nonneg hEta.le _)) hMoment
    _ = _ := by
      rw [← mul_assoc, pow_succ eta 2, ← mul_assoc, mul_div_cancel_right₀ _ hEta.ne']

/-- The fourth power of the characteristic modulus for a four-mode
quadratic Gaussian contains three selected modes. Its actual rational
determinant product is bounded using their threshold. -/
theorem four_mode_characteristic_determinant_tail : (8 / 325 : ℝ) ≤ 1 / 8 := by
  let spectrum (i : Fin 4) : ℝ :=
    if i = 0 then 1 / 2 else if i = 1 then 3 / 4 else if i = 2 then 1 else 1 / 4
  let selected : Finset (Fin 4) := Finset.univ.erase 3
  have hSelected (i : Fin 4) (hi : i ∈ selected) : (1 / 2 : ℝ) ≤ spectrum i := by
    fin_cases i
    · norm_num [spectrum]
    · norm_num [spectrum]
    · norm_num [spectrum]
    · exact (Finset.notMem_erase (3 : Fin 4) Finset.univ hi).elim
  have hCard : selected.card = 3 := by decide
  have hDet :
      (∏ i, 1 / (1 + 4 * (1 : ℝ) ^ 2 * (spectrum i) ^ 2)) = 8 / 325 := by
    norm_num [Fin.prod_univ_succ, spectrum]
  have h := planar_quadratic_characteristic_det_fourth_le spectrum selected 1 (1 / 2)
    (by norm_num) (by norm_num) hSelected
  calc
    _ = ∏ i, 1 / (1 + 4 * (1 : ℝ) ^ 2 * (spectrum i) ^ 2) := hDet.symm
    _ ≤ (1 / 2 : ℝ) ^ selected.card := h
    _ = _ := by rw [hCard]; norm_num

/-- A recorded unit axis and a terminal unit kernel with overlap three
fifths have an explicit joint frequency gap despite their nonzero covariance. -/
theorem one_record_joint_frequency_gap (u v : ℝ) :
    (16 / 43 : ℝ) * (u ^ 2 + v ^ 2) ≤ u ^ 2 + (6 / 5) * u * v + v ^ 2 := by
  have h := joint_terminal_record_frequency_coercivity u (16 / 25)
    (fun _ : Fin 1 => 3 / 5) (fun _ => v) (by norm_num)
  simp only [Fin.sum_univ_one] at h
  have hMax : max (1 + 2 * (3 / 5 : ℝ) ^ 2) (2 * (16 / 25)) = 43 / 25 := by
    rw [max_eq_left (by norm_num : (2 : ℝ) * (16 / 25) ≤ 1 + 2 * (3 / 5) ^ 2)]
    norm_num
  have hEnergy : (16 / 25 : ℝ) * u ^ 2 + (v + u * (3 / 5)) ^ 2 =
      u ^ 2 + (6 / 5) * u * v + v ^ 2 := by ring
  rw [hMax, hEnergy] at h
  calc
    _ = (25 / 43 : ℝ) * ((16 / 25) * (u ^ 2 + v ^ 2)) := by ring
    _ ≤ (25 / 43 : ℝ) * ((43 / 25) * (u ^ 2 + (6 / 5) * u * v + v ^ 2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerPlanarConditionalDensityRegression

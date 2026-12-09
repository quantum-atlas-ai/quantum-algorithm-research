module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# A certified quadratic moment of the original sech time measure

The original density has mass one half. Its normalized second moment is
bounded by an integrable density at twice the inverse temperature.
The bound is deliberately conservative and does not assert the exact moment.
-/

open MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem sq_le_two_mul_cosh (x : ℝ) : x ^ 2 ≤ 2 * Real.cosh x := by
  have h := le_hasSum (Real.hasSum_cosh x) 1 (fun j _ =>
    div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j)
      (Nat.cast_nonneg _))
  norm_num at h
  linarith

private theorem sq_mul_cosh_half_le (y : ℝ) :
    y ^ 2 * Real.cosh (y / 2) ≤ 8 * Real.cosh y := by
  have h := mul_le_mul_of_nonneg_right (sq_le_two_mul_cosh (y / 2))
    (Real.cosh_pos (y / 2)).le
  have hd := Real.cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring] at hd
  nlinarith [sq_nonneg (Real.sinh (y / 2))]

/-- A pointwise domination by the same physical density at parameter (2β). -/
theorem sq_mul_sechTimeDensity_le {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    t ^ 2 * sechTimeDensity β t ≤
      (4 * β ^ 2 / Real.pi ^ 2) * sechTimeDensity (2 * β) t := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hp : 0 < Real.pi := Real.pi_pos
  have hp0 : Real.pi ≠ 0 := ne_of_gt hp
  let y := 2 * Real.pi * t / β
  have hy : 2 * Real.pi * t / (2 * β) = y / 2 := by
    dsimp [y]
    field_simp
  have hscalar := sq_mul_cosh_half_le y
  have hscaled := mul_le_mul_of_nonneg_left hscalar (sq_nonneg β)
  have hyt : β ^ 2 * y ^ 2 = 4 * Real.pi ^ 2 * t ^ 2 := by
    dsimp [y]
    field_simp
    ring
  rw [← mul_assoc, hyt] at hscaled
  have hmain : Real.pi ^ 2 * t ^ 2 * Real.cosh (y / 2) ≤
      2 * β ^ 2 * Real.cosh y := by
    nlinarith [hscaled]
  unfold sechTimeDensity
  rw [hy]
  change t ^ 2 * (1 / (β * Real.cosh y)) ≤
    (4 * β ^ 2 / Real.pi ^ 2) * (1 / ((2 * β) * Real.cosh (y / 2)))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hmain hβ.le]

theorem sechTime_secondMoment_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) * t ^ 2) := by
  have h2β : 0 < 2 * β := by positivity
  have hdom := ((sechTimeDensity_integrable h2β).const_mul
    (4 * β ^ 2 / Real.pi ^ 2)).const_mul 2
  apply hdom.mono_nonneg
  · exact (((sechTimeDensity_continuous hβ).const_mul 2).mul
      (continuous_id.pow 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      mul_nonneg (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le) (sq_nonneg t)
  · exact Filter.Eventually.of_forall fun t => by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left (sq_mul_sechTimeDensity_le hβ t)
          (by norm_num : (0 : ℝ) ≤ 2)

/-- The normalized physical time measure has second moment at most (4β²/π²). -/
theorem integral_sechTime_secondMoment_le {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, (2 * sechTimeDensity β t) * t ^ 2) ≤
      4 * β ^ 2 / Real.pi ^ 2 := by
  have h2β : 0 < 2 * β := by positivity
  calc
    _ ≤ ∫ t : ℝ, (4 * β ^ 2 / Real.pi ^ 2) *
        (2 * sechTimeDensity (2 * β) t) := by
      apply integral_mono (sechTime_secondMoment_integrable hβ)
        (((sechTimeDensity_integrable h2β).const_mul 2).const_mul _)
      intro t
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left (sq_mul_sechTimeDensity_le hβ t)
          (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by rw [integral_const_mul, integral_two_mul_sechTimeDensity h2β, mul_one]

end QuantumAlgorithmResearch.GibbsParentHamiltonian

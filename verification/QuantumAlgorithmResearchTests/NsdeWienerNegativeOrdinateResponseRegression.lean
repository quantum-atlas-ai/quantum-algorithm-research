module

public import QuantumAlgorithmResearch.NsdeWiener.NegativeOrdinateResponse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical quadratic response for a translated occupation label
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNegativeOrdinateResponseRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual first diagonal of a normalized physical perturbation
has the two positive second-order contributions when the recorded
occupation is below half the magnitude of the negative initial offset. -/
theorem translated_occupation_quadratic_response_ge
    (x occupation B u v : ℝ) (hB : 0 < B) (hX : |x| ≤ B / 8)
    (hOcc : 0 ≤ occupation) (hOccUpper : occupation ≤ B / 2) :
    u ^ 2 / (64 * B ^ 2) + x ^ 2 * v ^ 2 / (4 * B ^ 4) -
      (32 * |x| / B ^ 3) * |u * v| ≤
      planarDiagonalQuadratic x (occupation - B) u v := by
  let y := occupation - B
  have hy : y ≤ 0 := by
    dsimp only [y]
    linarith only [hB, hOccUpper]
  have hYLow : B / 2 ≤ |y| := by
    rw [abs_of_nonpos hy]
    dsimp only [y]
    linarith only [hOccUpper]
  have hYHigh : |y| ≤ B := by
    rw [abs_of_nonpos hy]
    dsimp only [y]
    linarith only [hOcc]
  have hyNeg : y < 0 := by
    dsimp only [y]
    linarith only [hB, hOccUpper]
  have hn : 0 < x ^ 2 + y ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hyNeg.ne)
  obtain ⟨hxx, hyy, hxy⟩ := displaced_ordinate_quadratic_coefficients x y B hB hX
    hYLow hYHigh
  let n := x ^ 2 + y ^ 2
  let qxx := y ^ 2 * (y ^ 2 - 3 * x ^ 2) / n ^ 3
  let qxy := 4 * x * y * (x ^ 2 - y ^ 2) / n ^ 3
  let qyy := x ^ 2 * (3 * y ^ 2 - x ^ 2) / n ^ 3
  have hMixed : -(32 * |x| / B ^ 3 * |u * v|) ≤ qxy * (u * v) := by
    calc
      _ ≤ -(|qxy| * |u * v|) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hxy (abs_nonneg _))
      _ = -|qxy * (u * v)| := congrArg Neg.neg (abs_mul qxy (u * v)).symm
      _ ≤ _ := neg_abs_le _
  change _ ≤ planarDiagonalQuadratic x y u v
  have hPosX : (1 / (64 * B ^ 2)) * u ^ 2 ≤ qxx * u ^ 2 :=
    mul_le_mul_of_nonneg_right hxx (sq_nonneg u)
  have hPosY : (x ^ 2 / (4 * B ^ 4)) * v ^ 2 ≤ qyy * v ^ 2 :=
    mul_le_mul_of_nonneg_right hyy (sq_nonneg v)
  calc
    _ = (1 / (64 * B ^ 2)) * u ^ 2 + (x ^ 2 / (4 * B ^ 4)) * v ^ 2 +
        -(32 * |x| / B ^ 3 * |u * v|) := by ring
    _ ≤ qxx * u ^ 2 + qyy * v ^ 2 + qxy * (u * v) :=
      add_le_add (add_le_add hPosX hPosY) hMixed
    _ = _ := by
      rw [planar_diagonal_quadratic_coefficients x y u v hn.ne']
      dsimp only [qxx, qyy, qxy, n]
      ring

/-- The signed untagged bias retains a positive inverse-fourth bulk
contribution after discarding the exponential exceptional region and a
bounded higher-order remainder. -/
theorem untagged_bias_after_exponential_tail_ge
    (bias gain tail rate B eta remainder : ℝ)
    (hTail : 0 ≤ tail) (hRate : 0 < rate) (hB : 0 < B)
    (hChoose : 240 * tail ≤ gain * rate ^ 5 * B)
    (hRemainder : remainder ≤ gain * eta ^ 2 / (4 * B ^ 4))
    (hBias : gain * eta ^ 2 / B ^ 4 -
      tail * Real.exp (-(rate * B)) * eta ^ 2 - remainder ≤ bias) :
    gain * eta ^ 2 / (4 * B ^ 4) ≤ bias := by
  have hTailBound := exponential_tail_le_half_inverse_fourth gain tail rate B
    hTail hRate hB hChoose
  have hScaled :
      tail * Real.exp (-(rate * B)) * eta ^ 2 ≤ gain * eta ^ 2 / (2 * B ^ 4) :=
    (mul_le_mul_of_nonneg_right hTailBound (sq_nonneg eta)).trans_eq (by ring)
  calc
    _ = gain * eta ^ 2 / B ^ 4 - gain * eta ^ 2 / (2 * B ^ 4) -
        gain * eta ^ 2 / (4 * B ^ 4) := by
      field_simp [hB.ne']
      ring
    _ ≤ gain * eta ^ 2 / B ^ 4 - tail * Real.exp (-(rate * B)) * eta ^ 2 - remainder :=
      sub_le_sub (sub_le_sub_left hScaled _) hRemainder
    _ ≤ _ := hBias

end QuantumAlgorithmResearchTests.NsdeWienerNegativeOrdinateResponseRegression

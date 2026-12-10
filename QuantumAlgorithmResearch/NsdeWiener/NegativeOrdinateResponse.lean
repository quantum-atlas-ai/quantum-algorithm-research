module

public import QuantumAlgorithmResearch.NsdeWiener.PlanarConditionalDensity
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Positive diagonal response far from the normalization singularity

A large ordinate makes both pure covariance contributions positive.
The mixed term has an additional inverse ordinate scale at a bounded
abscissa.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- On the bulk where the ordinate is comparable to the displacement
scale, both pure terms of the actual normalization response are
positive. The mixed coefficient is bounded by the abscissa divided
by the cube of the scale. -/
public theorem displaced_ordinate_quadratic_coefficients
    (x y B : ℝ) (hB : 0 < B) (hX : |x| ≤ B / 8)
    (hYLow : B / 2 ≤ |y|) (hYHigh : |y| ≤ B) :
    (1 / (64 * B ^ 2) ≤ y ^ 2 * (y ^ 2 - 3 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 3) ∧
    (x ^ 2 / (4 * B ^ 4) ≤ x ^ 2 * (3 * y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 3) ∧
    (|4 * x * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 3| ≤ 32 * |x| / B ^ 3) := by
  let n := x ^ 2 + y ^ 2
  have hBSq : 0 < B ^ 2 := sq_pos_of_pos hB
  have hHalf : 0 < B / 2 := half_pos hB
  have hyPos : 0 < |y| := hHalf.trans_le hYLow
  have hXSq : x ^ 2 ≤ B ^ 2 / 64 := by
    have hSquare := pow_le_pow_left₀ (abs_nonneg x) hX 2
    rw [sq_abs] at hSquare
    nlinarith only [hSquare]
  have hYSqLow : B ^ 2 / 4 ≤ y ^ 2 := by
    have hSquare := pow_le_pow_left₀ hHalf.le hYLow 2
    rw [sq_abs] at hSquare
    nlinarith only [hSquare]
  have hYSqHigh : y ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hYHigh 2
  have hYToN : y ^ 2 ≤ n := le_add_of_nonneg_left (sq_nonneg x)
  have hn : 0 < n :=
    (div_pos hBSq (by norm_num : (0 : ℝ) < 4)).trans_le (hYSqLow.trans hYToN)
  have hnCube : n ^ 3 ≤ 2 * B ^ 6 := by
    have hnUpper : n ≤ (5 / 4) * B ^ 2 := by
      dsimp only [n]
      linarith only [hXSq, hYSqHigh, hBSq]
    calc
      _ ≤ ((5 / 4) * B ^ 2) ^ 3 := pow_le_pow_left₀ hn.le hnUpper 3
      _ = (125 / 64) * B ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hB.le _)
  have hxx : B ^ 2 / 8 ≤ y ^ 2 - 3 * x ^ 2 := by
    linarith only [hXSq, hYSqLow, hBSq]
  have hyy : B ^ 2 / 2 ≤ 3 * y ^ 2 - x ^ 2 := by
    linarith only [hXSq, hYSqLow, hBSq]
  have hxxPos : 0 ≤ y ^ 2 - 3 * x ^ 2 :=
    (div_nonneg hBSq.le (by norm_num : (0 : ℝ) ≤ 8)).trans hxx
  have hyyPos : 0 ≤ 3 * y ^ 2 - x ^ 2 :=
    (div_nonneg hBSq.le (by norm_num : (0 : ℝ) ≤ 2)).trans hyy
  refine ⟨?_, ?_, ?_⟩
  · change _ ≤ _ / n ^ 3
    calc
      _ = ((B ^ 2 / 4) * (B ^ 2 / 8)) / (2 * B ^ 6) := by
        field_simp [hB.ne']
        ring
      _ ≤ (y ^ 2 * (y ^ 2 - 3 * x ^ 2)) / (2 * B ^ 6) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hYSqLow hxx (div_nonneg hBSq.le (by norm_num)) (sq_nonneg y))
          (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg y) hxxPos)
        (pow_pos hn _) hnCube
  · change _ ≤ _ / n ^ 3
    calc
      _ = (x ^ 2 * (B ^ 2 / 2)) / (2 * B ^ 6) := by
        field_simp [hB.ne']
        ring
      _ ≤ (x ^ 2 * (3 * y ^ 2 - x ^ 2)) / (2 * B ^ 6) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyy (sq_nonneg x))
          (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg x) hyyPos)
        (pow_pos hn _) hnCube
  · change |4 * x * y * (x ^ 2 - y ^ 2) / n ^ 3| ≤ _
    have hDifference : |x ^ 2 - y ^ 2| ≤ n := by
      apply abs_le.mpr
      dsimp only [n]
      constructor <;> linarith only [sq_nonneg x, sq_nonneg y]
    have hFourth : |y| ^ 4 ≤ n ^ 2 := by
      calc
        _ = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg y) hYToN 2
    calc
      _ = (4 * |x| * |y| * |x ^ 2 - y ^ 2|) / n ^ 3 := by
        simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_pos (pow_pos hn 3)]
      _ ≤ (4 * |x| * |y| * n) / n ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDifference (by positivity))
          (pow_nonneg hn.le _)
      _ = (4 * |x| * |y|) / n ^ 2 := by field_simp [hn.ne']
      _ ≤ (4 * |x| * |y|) / |y| ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hyPos 4) hFourth
      _ = (4 * |x|) / |y| ^ 3 := by field_simp [hyPos.ne']
      _ ≤ (4 * |x|) / (B / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hHalf 3)
          (pow_le_pow_left₀ hHalf.le hYLow 3)
      _ = _ := by
        rw [div_pow, div_div_eq_mul_div]
        ring

/-- A displaced Gaussian tail can absorb at most half an inverse-fourth
bulk coefficient. The threshold follows from the fifth exponential
series term and makes the order of the two parameter choices explicit. -/
public theorem exponential_tail_le_half_inverse_fourth
    (gain tail rate B : ℝ) (hTail : 0 ≤ tail) (hRate : 0 < rate) (hB : 0 < B)
    (hChoose : 240 * tail ≤ gain * rate ^ 5 * B) :
    tail * Real.exp (-(rate * B)) ≤ gain / (2 * B ^ 4) := by
  have hArgument : 0 < rate * B := mul_pos hRate hB
  have hSeries : (rate * B) ^ 5 / 120 ≤ Real.exp (rate * B) := by
    simpa [Nat.factorial_succ] using
      Real.pow_div_factorial_le_exp (x := rate * B) hArgument.le 5
  have hCleared : (rate * B) ^ 5 ≤ Real.exp (rate * B) * 120 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).1 hSeries
  have hReciprocal : Real.exp (-(rate * B)) ≤ 120 / (rate * B) ^ 5 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (pow_pos hArgument 5)).2
    calc
      _ = (rate * B) ^ 5 / Real.exp (rate * B) := by ring
      _ ≤ 120 := by
        apply (div_le_iff₀ (Real.exp_pos _)).2
        simpa only [mul_comm] using hCleared
  calc
    _ ≤ tail * (120 / (rate * B) ^ 5) := mul_le_mul_of_nonneg_left hReciprocal hTail
    _ = (120 * tail) / (rate ^ 5 * B ^ 5) := by
      rw [mul_pow, ← mul_div_assoc, mul_comm tail 120]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos (pow_pos hRate _) (pow_pos hB _))
        (mul_pos (by norm_num) (pow_pos hB _))).2
      calc
        _ = (240 * tail) * B ^ 4 := by ring
        _ ≤ (gain * rate ^ 5 * B) * B ^ 4 :=
          mul_le_mul_of_nonneg_right hChoose (pow_nonneg hB.le _)
        _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener

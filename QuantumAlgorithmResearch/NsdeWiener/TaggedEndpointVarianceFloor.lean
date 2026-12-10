module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Different coordinate variances in a planar terminal density

Regression after revealing the first coordinate and transverse covariance
relative to the terminal mean bound the same raw second-moment determinant.
Together they control both a nonzero terminal mean and a small-mean floor.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- A raw second-moment determinant has both a regression lower bound and
a transverse lower bound from uncertainty in the two physical coordinates. -/
public theorem tagged_raw_det_regression_and_transverse
    (x y tau sigma covariance conditional : ℝ)
    (hTau : 0 < tau)
    (hCov : |covariance| ≤ tau * sigma)
    (hReg : conditional ^ 2 ≤ sigma ^ 2 - (covariance / tau) ^ 2) :
    let det := (x ^ 2 + tau ^ 2) * (y ^ 2 + sigma ^ 2) - (x * y + covariance) ^ 2
    (x ^ 2 + tau ^ 2) * conditional ^ 2 ≤ det ∧
      (tau * |y| - sigma * |x|) ^ 2 ≤ det := by
  intro det
  have hIdentity : det =
      (x ^ 2 + tau ^ 2) * (sigma ^ 2 - (covariance / tau) ^ 2) +
        (tau * y - (covariance / tau) * x) ^ 2 := by
    dsimp only [det]
    field_simp [ne_of_gt hTau] <;> ring
  constructor
  · calc
      _ ≤ (x ^ 2 + tau ^ 2) * (sigma ^ 2 - (covariance / tau) ^ 2) :=
        mul_le_mul_of_nonneg_left hReg (by positivity)
      _ ≤ _ := by
        rw [hIdentity]
        exact le_add_of_nonneg_right (sq_nonneg _)
  · have hCovSq : covariance ^ 2 ≤ tau ^ 2 * sigma ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg covariance) hCov 2
    have hCross : covariance * x * y ≤ tau * sigma * |x| * |y| := by
      calc
        _ ≤ |covariance * x * y| := le_abs_self _
        _ = |covariance| * |x| * |y| := by simp only [abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCov (abs_nonneg x)) (abs_nonneg y)
    have hX := congrArg (fun z : ℝ => sigma ^ 2 * z) (sq_abs x)
    have hY := congrArg (fun z : ℝ => tau ^ 2 * z) (sq_abs y)
    dsimp only [det]
    nlinarith only [hCovSq, hCross, hX, hY]

/-- The regression and transverse bounds together control the entire
terminal mean and give a determinant floor even when that mean is small. -/
public theorem tagged_transverse_regression_radial_floor
    (x y tau eta sigma delta cap det : ℝ)
    (hTau : 0 ≤ tau) (hEta : tau ≤ eta)
    (hDelta : 0 ≤ delta) (hDeltaCap : delta ≤ 1) (hCap : 0 ≤ cap)
    (hSigma : sigma ≤ eta * cap)
    (hReg : (x ^ 2 + tau ^ 2) * (eta * delta) ^ 2 ≤ det)
    (hTrans : (tau * |y| - sigma * |x|) ^ 2 ≤ det) :
    (tau * delta) ^ 2 * (x ^ 2 + y ^ 2) ≤ (1 + (1 + cap) ^ 2) * det ∧
      (tau * (eta * delta)) ^ 2 ≤ det := by
  have hDet : 0 ≤ det := (sq_nonneg _).trans hTrans
  have hX : eta * delta * |x| ≤ Real.sqrt det := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = x ^ 2 * (eta * delta) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (x ^ 2 + tau ^ 2) * (eta * delta) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := hReg
  have hTauX : tau * delta * |x| ≤ Real.sqrt det :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEta hDelta) (abs_nonneg x)).trans hX
  have hDiff : tau * |y| - sigma * |x| ≤ Real.sqrt det :=
    Real.le_sqrt_of_sq_le hTrans
  have hTauY : tau * delta * |y| ≤ (1 + cap) * Real.sqrt det := by
    calc
      _ = delta * (tau * |y| - sigma * |x|) + delta * (sigma * |x|) := by ring
      _ ≤ delta * Real.sqrt det + delta * ((eta * cap) * |x|) :=
        add_le_add (mul_le_mul_of_nonneg_left hDiff hDelta)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSigma (abs_nonneg x)) hDelta)
      _ = delta * Real.sqrt det + cap * (eta * delta * |x|) := by ring
      _ ≤ 1 * Real.sqrt det + cap * Real.sqrt det :=
        add_le_add (mul_le_mul_of_nonneg_right hDeltaCap (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hX hCap)
      _ = _ := by ring
  constructor
  · calc
      _ = (tau * delta * |x|) ^ 2 + (tau * delta * |y|) ^ 2 := by
        simp only [mul_pow, sq_abs]
        ring
      _ ≤ (Real.sqrt det) ^ 2 + ((1 + cap) * Real.sqrt det) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (by positivity) hTauX 2)
          (pow_le_pow_left₀ (by positivity) hTauY 2)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hDet]
        ring
  · calc
      _ = tau ^ 2 * (eta * delta) ^ 2 := mul_pow _ _ _
      _ ≤ (x ^ 2 + tau ^ 2) * (eta * delta) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := hReg

end QuantumAlgorithmResearch.NsdeWiener

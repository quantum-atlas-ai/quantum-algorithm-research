module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Conditional characteristic readout of a planar direction
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory
open scoped InnerProductSpace

/-- The Laplace-damped complex response of a fixed planar terminal sample. -/
public noncomputable def taggedDampedDirectionResponse (x y : ℝ) : ℂ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ),
    (↑(|x|) : ℂ) * Complex.exp (-((↑(|x|) : ℂ) - (y : ℂ) * Complex.I) * (t : ℂ))

/-- The damped characteristic integral is the scalar resolvent of the
downstream coordinate at the positive upstream damping scale. -/
public theorem tagged_damped_direction_response_eq_div (x y : ℝ) (hx : x ≠ 0) :
    taggedDampedDirectionResponse x y =
      (↑(|x|) : ℂ) / ((↑(|x|) : ℂ) - (y : ℂ) * Complex.I) := by
  let z : ℂ := (↑(|x|) : ℂ) - (y : ℂ) * Complex.I
  have hre : z.re = |x| := by simp [z, Complex.mul_re]
  have hdecay : (-z).re < 0 := by
    rw [Complex.neg_re, hre]
    exact neg_lt_zero.mpr (abs_pos.mpr hx)
  change (∫ t : ℝ in Set.Ioi (0 : ℝ),
    (↑(|x|) : ℂ) * Complex.exp ((-z) * (t : ℂ))) = (↑(|x|) : ℂ) / z
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hdecay]
  simp [div_eq_mul_inv, mul_assoc]

/-- The real part and the signed imaginary part recover the first diagonal
and mixed entries of the normalized physical direction projector. -/
public theorem tagged_damped_direction_projector_entries (x y : ℝ) (hx : x ≠ 0) :
    (taggedDampedDirectionResponse x y).re = x ^ 2 / (x ^ 2 + y ^ 2) ∧
      (x / |x|) * (taggedDampedDirectionResponse x y).im = x * y / (x ^ 2 + y ^ 2) := by
  let z : ℂ := (↑(|x|) : ℂ) - (y : ℂ) * Complex.I
  have hre : z.re = |x| := by simp [z, Complex.mul_re]
  have him : z.im = -y := by simp [z, Complex.mul_im]
  have hnorm : Complex.normSq z = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    simp only [← pow_two, sq_abs, neg_sq]
  have hden : 0 < x ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hAbs : 0 < |x| := abs_pos.mpr hx
  rw [tagged_damped_direction_response_eq_div x y hx]
  change ((↑(|x|) : ℂ) / z).re = x ^ 2 / (x ^ 2 + y ^ 2) ∧
    (x / |x|) * ((↑(|x|) : ℂ) / z).im = x * y / (x ^ 2 + y ^ 2)
  constructor
  · simp [Complex.div_re, hre, him, hnorm, ← pow_two, sq_abs]
  · simp only [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, hre, him, hnorm,
      zero_mul, zero_div, zero_sub, mul_neg, neg_div, neg_neg]
    field_simp [ne_of_gt hAbs, ne_of_gt hden] <;> ring

/-- Projecting a witness intercept off its affine endpoint slope gives an
attained lower bound for its energy at every revealed endpoint value. -/
public theorem tagged_affine_witness_energy_split
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (intercept slope : E) (hSlope : slope ≠ 0) (g : ℝ) :
    let a := ⟪intercept, slope⟫_ℝ / ‖slope‖ ^ 2
    ‖intercept + g • slope‖ ^ 2 =
      ‖intercept - a • slope‖ ^ 2 + ‖(g + a) • slope‖ ^ 2 := by
  intro a
  have hNorm : ‖slope‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (norm_pos_iff.mpr hSlope))
  have hOrth : ⟪intercept - a • slope, slope⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ⟪intercept, slope⟫_ℝ -
      (⟪intercept, slope⟫_ℝ / ‖slope‖ ^ 2) * ‖slope‖ ^ 2 = 0
    rw [div_mul_cancel₀ _ hNorm, sub_self]
  have hOrthAffine : ⟪intercept - a • slope, (g + a) • slope⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hOrth, mul_zero]
  have hSplit : intercept - a • slope + (g + a) • slope = intercept + g • slope := by
    rw [add_smul, add_comm (g • slope) (a • slope), ← add_assoc, sub_add_cancel]
  calc
    _ = ‖intercept - a • slope + (g + a) • slope‖ ^ 2 :=
      congrArg (fun x : E => ‖x‖ ^ 2) hSplit.symm
    _ = _ := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hOrthAffine

end QuantumAlgorithmResearch.NsdeWiener

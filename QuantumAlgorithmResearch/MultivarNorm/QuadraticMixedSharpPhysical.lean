module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticRaw
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Three-dimensional physical attainers from the frontier source -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem sharp_row_bound (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r^2+s^2=1) (u v : ℂ) :
    ‖(r : ℂ)*u + (s : ℂ)*v‖^2 ≤ ‖u‖^2+‖v‖^2 := by
  have ht : ‖(r : ℂ)*u + (s : ℂ)*v‖ ≤ r*‖u‖+s*‖v‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_nonneg hs] using norm_add_le ((r : ℂ)*u) ((s : ℂ)*v)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  have hid : (r*‖u‖+s*‖v‖)^2 + (s*‖u‖-r*‖v‖)^2 =
      (r^2+s^2)*(‖u‖^2+‖v‖^2) := by ring
  rw [hrs, one_mul] at hid
  nlinarith only [hsq, hid, sq_nonneg (s*‖u‖-r*‖v‖)]

/-- Both sign choices satisfy the complete specified block, including its identity channel. -/
theorem quadratic_mixed_sharp_contraction (neg : Bool) :
    ‖packingJointBlock quadraticF (quadraticMixedSharpTuple neg)‖ ≤ 1 := by
  apply l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hcoeff : (Real.sqrt 3 * Real.sqrt 7 / 7)^2 + (2 * Real.sqrt 7 / 7)^2 = 1 := by
    norm_num [mul_pow, div_pow, Real.sq_sqrt]
  have hrow := sharp_row_bound (Real.sqrt 3 * Real.sqrt 7 / 7)
    (2 * Real.sqrt 7 / 7) (by positivity) (by positivity) hcoeff
    ((if neg then (-1 : ℂ) else 1) * v (Sum.inl 1,2)) (v (Sum.inl 2,1))
  have hfactor : (2 : ℂ) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 7 : ℂ) / 14) =
      (Real.sqrt 3 : ℂ) * (Real.sqrt 7 : ℂ) / 7 := by ring
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases neg <;>
    norm_num [norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
      packingJointBlock, quadraticF, quadraticMixedSharpTuple, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two,
      norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (Real.sqrt_nonneg 7),
      mul_pow, div_pow, Real.sq_sqrt, Matrix.one_apply, h02, h12, h21, hfactor, mul_neg, neg_mul] at hrow ⊢ <;>
    nlinarith only [hrow, sq_nonneg ‖v (Sum.inl 0,0)‖, sq_nonneg ‖v (Sum.inl 0,1)‖,
      sq_nonneg ‖v (Sum.inl 0,2)‖, sq_nonneg ‖v (Sum.inl 1,0)‖,
      sq_nonneg ‖v (Sum.inl 1,1)‖, sq_nonneg ‖v (Sum.inl 1,2)‖,
      sq_nonneg ‖v (Sum.inl 2,0)‖, sq_nonneg ‖v (Sum.inl 2,1)‖,
      sq_nonneg ‖v (Sum.inl 2,2)‖]

end QuantumAlgorithmResearch.MultivarNorm

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyModel
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Geometry of a whole reverse Cayley block

A positive leading coefficient and a nonnegative real discriminant suffice
for every zero of the reverse homogeneous Cayley transform to have unit norm.
The argument includes a zero discriminant and does not take root data, square
recognition, or a unit-norm certificate as input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped ComplexOrder

/-- The constant coefficient cannot vanish under the real-root conditions. -/
theorem boundary_cayley_originSq_pos (b : BoundaryCayleyBlock) (hu : 0 < b.u)
    (hd : 0 ≤ b.v ^ 2 - 4 * b.u * b.w) : 0 < boundaryCayleyOriginSq b := by
  unfold boundaryCayleyOriginSq
  by_contra! hn
  have hw : b.w - b.u = 0 := by nlinarith [sq_nonneg b.v]
  have hv : b.v = 0 := by nlinarith [sq_nonneg (b.w - b.u)]
  rw [sub_eq_zero.mp hw, hv] at hd
  nlinarith [sq_pos_of_pos hu]

/-- Nonzero constant coefficient, stated using only its positive squared norm. -/
theorem boundary_cayley_origin_ne_zero (b : BoundaryCayleyBlock)
    (hS : 0 < boundaryCayleyOriginSq b) :
    ((b.w - b.u : ℤ) : ℂ) + (b.v : ℂ) * Complex.I ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, mul_zero, mul_one,
    sub_zero, zero_add, add_zero] at hre him
  have hr : b.w - b.u = 0 := by exact_mod_cast hre
  have hi : b.v = 0 := by exact_mod_cast him
  simp [boundaryCayleyOriginSq, hr, hi] at hS

/-- The omitted Cayley pole is evaluated explicitly, not lost by division. -/
theorem boundary_cayley_reverse_eval_one (b : BoundaryCayleyBlock) :
    (boundaryCayleyReverse b).eval 1 = -4 * (b.u : ℂ) := by
  simp only [boundaryCayleyReverse, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
    one_pow, mul_one]
  push_cast
  ring

/-- A positive leading coefficient excludes a zero at the Cayley pole. -/
theorem boundary_cayley_reverse_one_ne_zero (b : BoundaryCayleyBlock)
    (hu : 0 < b.u) : (boundaryCayleyReverse b).eval 1 ≠ 0 := by
  rw [boundary_cayley_reverse_eval_one]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast (ne_of_gt hu))

/-- The exact inverse constant coefficient makes the block normalized at zero. -/
theorem boundary_cayley_normalized_eval_zero (b : BoundaryCayleyBlock)
    (hS : 0 < boundaryCayleyOriginSq b) :
    (boundaryCayleyNormalized b).eval 0 = 1 := by
  have h0 := boundary_cayley_origin_ne_zero b hS
  push_cast at h0
  simp [boundaryCayleyNormalized, boundaryCayleyReverse, h0]

private theorem inverse_cayley_im_zero_norm (z : ℂ) (hz : z ≠ 1)
    (him : (Complex.I * (1 + z) / (1 - z)).im = 0) : ‖z‖ = 1 := by
  have hden : Complex.normSq (1 - z) ≠ 0 := by
    intro hzero
    exact (sub_ne_zero.mpr (Ne.symm hz)) (Complex.normSq_eq_zero.mp hzero)
  simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.sub_re, Complex.sub_im, zero_mul, one_mul, zero_add,
    zero_sub] at him
  rw [← sub_div] at him
  have hnum := (div_eq_zero_iff.mp him).resolve_right hden
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg z]

private theorem quadratic_roots_real (u v w : ℝ) (hu : 0 < u)
    (hd : 0 ≤ v ^ 2 - 4 * u * w) (t : ℂ)
    (ht : (u : ℂ) * t ^ 2 + (v : ℂ) * t + w = 0) : t.im = 0 := by
  have hs : (2 * (u : ℂ) * t + v) ^ 2 = ((v ^ 2 - 4 * u * w : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (u : ℂ)) * ht
  have hnonneg : 0 ≤ (2 * (u : ℂ) * t + v) ^ 2 := by
    rw [hs]
    exact Complex.zero_le_real.mpr hd
  have him : 2 * u * t.im = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using (Complex.sq_nonneg_iff.mp hnonneg)
  nlinarith

private theorem reverse_roots_norm (u v w : ℝ) (hu : 0 < u)
    (hd : 0 ≤ v ^ 2 - 4 * u * w) (z : ℂ) (hz : z ≠ 1)
    (he : ((w : ℂ) - u + v * Complex.I) - 2 * (u + w) * z +
      ((w : ℂ) - u - v * Complex.I) * z ^ 2 = 0) : ‖z‖ = 1 := by
  let t := Complex.I * (1 + z) / (1 - z)
  have hone : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have ht : (u : ℂ) * t ^ 2 + v * t + w = 0 := by
    dsimp [t]
    field_simp [hone]
    linear_combination he + ((u : ℂ) * (1 + z) ^ 2) * Complex.I_sq
  exact inverse_cayley_im_zero_norm z hz (quadratic_roots_real u v w hu hd t ht)

/-- Every complex root lies on the unit circle, including repeated roots. -/
theorem boundary_cayley_reverse_root_norm (b : BoundaryCayleyBlock)
    (hu : 0 < b.u) (hd : 0 ≤ b.v ^ 2 - 4 * b.u * b.w)
    (z : ℂ) (hz : (boundaryCayleyReverse b).eval z = 0) : ‖z‖ = 1 := by
  have hz1 : z ≠ 1 := by
    intro hz1
    subst z
    exact boundary_cayley_reverse_one_ne_zero b hu hz
  have he := hz
  simp only [boundaryCayleyReverse, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at he
  push_cast at he
  apply reverse_roots_norm (b.u : ℝ) (b.v : ℝ) (b.w : ℝ)
    (by exact_mod_cast hu) (by exact_mod_cast hd) z hz1
  simpa only [Complex.ofReal_intCast] using he

/-- The complete local G3 geometry contract, independent of square recognition. -/
theorem boundary_cayley_circle_geometry :
    ∀ b : BoundaryCayleyBlock, 0 < b.u → 0 ≤ b.v ^ 2 - 4 * b.u * b.w →
      0 < boundaryCayleyOriginSq b ∧
      (boundaryCayleyReverse b).eval 1 ≠ 0 ∧
      (boundaryCayleyNormalized b).eval 0 = 1 ∧
      ∀ z : ℂ, (boundaryCayleyReverse b).eval z = 0 → ‖z‖ = 1 := by
  intro b hu hd
  have hS := boundary_cayley_originSq_pos b hu hd
  exact ⟨hS, boundary_cayley_reverse_one_ne_zero b hu,
    boundary_cayley_normalized_eval_zero b hS,
    boundary_cayley_reverse_root_norm b hu hd⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
